"""An exact support factorization of the Petersen spoke cut.

Use 0,1,2,3 for 0,1,w,w+1 over F_2 with w^2=w+1. As an independent
check, expand the pattern directly into 2 by 2 binary blocks and compute
its binary rank. No external dependencies. Run with assertions enabled.
"""

from collections import Counter
from itertools import product
import sys

from petersen import left, right, supports
from spoke_tables import pack


def singleton(word):
    return next(i for i, v in enumerate(word) if word.count(v) == 1)


def weight(row, col):
    # The canonical outer word, starting at its singleton, is 20101
    # up to relabelling. Its next two colours determine the orientation.
    i, j = singleton(row), singleton(col)
    offset = (j - i) % 5
    assert offset
    if offset <= 2:
        return 1
    step = (row[(i + 2) % 5] - row[(i + 1) % 5]) % 3
    return 3 if step == 1 else 2


def mul(a, b):
    # The three nonzero elements are 1, w and w^2, in that order.
    return (a + b - 2) % 3 + 1 if a and b else 0


def factor(m):
    r = [row[:] for row in m]
    pivots = []
    for j in range(len(r[0])):
        i = len(pivots)
        k = next((k for k in range(i, len(r)) if r[k][j]), None)
        if k is None:
            continue
        inverse = {1: 1, 2: 3, 3: 2}[r[k][j]]
        row = [mul(inverse, v) for v in r[k]]
        r[k], r[i] = r[i], row
        for other in range(len(r)):
            if other != i and r[other][j]:
                c = r[other][j]
                r[other] = [a ^ mul(c, b) for a, b in zip(r[other], row)]
        pivots.append(j)
    assert all(not any(row) for row in r[len(pivots):])
    return [[row[j] for j in pivots] for row in m], r[:len(pivots)]


def dot(x, y):
    out = 0
    for a, b in zip(x, y, strict=True):
        out ^= mul(a, b)
    return out


def binary_rows():
    # Independently regenerate proper words and use binary multiplication
    # matrices on the basis 1,w. Each pair lists the two rows in little endian.
    def cycle(d):
        return [v for v in product(range(3), repeat=5)
                if all(v[i] != v[(i + d) % 5] for i in range(5))]

    blocks = [(0, 0), (1, 2), (2, 3), (3, 1)]
    y = cycle(2)
    for x in cycle(1):
        a = b = 0
        i = next(i for i in range(5) if x[(i+1) % 5] == x[(i+3) % 5]
                 and x[(i+2) % 5] == x[(i+4) % 5])
        even = (x[(i+1) % 5], x[(i+2) % 5]) in [(0, 1), (1, 2), (2, 0)]
        for t, v in enumerate(y):
            if any(col == val for col, val in zip(x, v)):
                continue
            j = v.index(next(k for k in range(3) if v.count(k) == 1))
            s = (i - j) % 5
            z = 1 if s in (3, 4) else 3 if even else 2
            c, d = blocks[z]
            a |= c << (2*t)
            b |= d << (2*t)
        yield a
        yield b


def binary_rank(rows):
    basis = {}
    for x in rows:
        while x and x.bit_length() in basis:
            x ^= basis[x.bit_length()]
        if x:
            basis[x.bit_length()] = x
    return len(basis)


def characters(m):
    """Check all four offsets in the two-orientation description."""
    def describe(word, base):
        i = singleton(word)
        a = word[(i + base.index(0)) % 5]
        b = word[(i + base.index(1)) % 5]
        s = 1 if (b-a) % 3 == 1 else -1
        assert all(word[(i+j) % 5] == (a+s*t) % 3 for j, t in enumerate(base))
        return i, a, s

    columns = {describe(word, (2, 0, 0, 1, 1)): j for j, word in enumerate(right)}
    assert len(columns) == 30
    for word, row in zip(left, m, strict=True):
        i, x, s = describe(word, (2, 0, 1, 0, 1))
        predicted = [0] * 30
        for d, y, t in [(1, x-s, s), (2, x-s, -s), (-2, x, -s), (-1, x+s, s)]:
            j = columns[(i+d) % 5, y % 3, t]
            predicted[j] = 1 if d > 0 else 3 if s > 0 else 2
        assert row == predicted


def matrices():
    m = [[weight(x, y) if j in supports[i] else 0
          for j, y in enumerate(right)] for i, x in enumerate(left)]
    characters(m)
    a, b = factor(m)
    assert len(b) == 21
    assert [[dot(row, col) for col in zip(*b)] for row in a] == m
    assert binary_rank(binary_rows()) == 42
    binary = [[int(bool(z)) for z in row] for row in m]
    assert len(factor(binary)[1]) == 26
    return m, a, b


if __name__ == "__main__":
    m, a, b = matrices()
    if sys.argv[1:] == ["--lean"]:
        for name, grid in zip(["target", "rows", "cols"], (m, a, b)):
            print(f"def {name} := table {len(grid[0])}\n  {pack(sum(grid, []), 4)}\n")
    else:
        print("weights", sorted(Counter(sum(m, [])).items()))
        print("rank 21, binary expansion rank 42, unweighted in characteristic two 26")
