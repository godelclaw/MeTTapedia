"""Permutation arrays from complementary rows grouped as in lv1xx E3488142.

Each tensor slot occupies two source and three target letters, or the
transpose of that rectangle. Indices in the generator are zero based.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import prod

T = ("a0dd00", "aa0d00", "00b0ee", "00bb0e", "ff00c0", "0f00cc")
PAIRS = ((0, 5), (1, 2), (3, 4))


def size(k):
    return max(2 * k + 2, (5 * k + 1) // 2)


def sign(p):
    return (-1) ** sum(x > y for i, x in enumerate(p) for y in p[i + 1 :])


def entries(row, flips, switch):
    """Finish a partial matching by one of two orders on the unused letters."""
    k = len(row)
    n = size(k)
    p = [None] * n
    r = c = 0
    for h, (i, f) in enumerate(zip(row, flips)):
        j = i // 2
        x, y = j, (j + 1) % 3
        if f:
            x, y = y, x
        if h % 2 == 0:
            p[r], p[r + 1] = c + x, c + y
            r += 2
            c += 3
        else:
            p[r + x], p[r + y] = c, c + 1
            r += 3
            c += 2
    u = [i for i in range(n) if p[i] is None]
    v = sorted(set(range(n)).difference(p))
    assert len(u) == len(v) == n - 2 * k >= 2
    if switch:
        v[0], v[1] = v[1], v[0]
    for i, j in zip(u, v):
        p[i] = j
    return tuple(p)


def block(k):
    total = 0
    n = size(k)
    for row in product(range(6), repeat=k):
        base = entries(row, [0] * k, False)
        first = sign(base)
        for sw in [False, True]:
            for flips in product([0, 1], repeat=k):
                p = entries(row, flips, sw)
                assert sorted(p) == list(range(n))
                assert sign(p) == first * (-1) ** (sum(flips) + sw)
                total += 1
    assert total == 2 * 12**k
    print(f"{k} slots on {n} letters, {total} local choices checked")


def mat(k):
    """Generate the square array one row at a time."""
    for tags in product(PAIRS, repeat=k):
        rows = list(product(*tags))
        for i in range(2**k):
            line = []
            for cols in product(range(6), repeat=k):
                choices = [
                    (j, r)
                    for j, r in enumerate(rows)
                    if all(T[x][y] != "0" for x, y in zip(r, cols))
                ]
                assert len(choices) == 1
                j, r = choices[0]
                flips = [T[x][y] in "def" for x, y in zip(r, cols)]
                p = entries(r, flips, i == j and i != 0)
                line.append(p)
            yield line


def rank(a):
    piv = {}
    for line in a:
        v = list(map(Fraction, line))
        for j in range(len(v)):
            if v[j]:
                if j in piv:
                    v = [x - v[j] * y for x, y in zip(v, piv[j])]
                else:
                    piv[j] = [x / v[j] for x in v]
                    break
    return len(piv)


def value(p):
    return prod(1 + (2 * i + 1) * (j + 1) for i, j in enumerate(p))


def calc(k):
    a = list(mat(k))
    assert len(a) == 6**k and all(len(row) == 6**k for row in a)
    edge = rank([[value(p) for p in line] for line in a])
    signs = rank([[sign(p) for p in row] for row in a])
    assert (edge, signs) == (4**k, 6**k)
    print("Specialized rank and sign rank", k, edge, signs)
    if k == 1:
        print(
            *[" ".join("".join(str(i + 1) for i in p) for p in row) for row in a],
            sep="\n",
        )
        determinant = sum(
            sign(pi) * prod(sign(a[i][pi[i]]) for i in range(6))
            for pi in permutations(range(6))
        )
        assert determinant == -32
        for rows in combinations(range(6), 5):
            for cols in combinations(range(6), 5):
                c = Counter()
                for f in permutations(range(5)):
                    # Equal multisets at each input letter give equal edge products.
                    labels = [a[i][cols[f[u]]] for u, i in enumerate(rows)]
                    c[tuple(tuple(sorted(x)) for x in zip(*labels))] += sign(f)
                assert all(n == 0 for n in c.values())
        print("All 36 order-five minors vanish, sign determinant", determinant)


def check_mixing():
    for a, b in PAIRS:
        for x, y in zip(T[a], T[b]):
            assert (x == "0") != (y == "0")
    # A switch of a single leftover letter is impossible. If the
    # alternative duplicates the original, every row group collapses.
    a = list(mat(1))
    for first, second in zip(a[::2], a[1::2]):
        assert first != second
        assert any(sign(p) != sign(q) for p, q in zip(first, second))
    assert rank([[sign(p) for p in line] for line in a[::2] for _ in range(2)]) == 3


if __name__ == "__main__":
    for slots in range(1, 5):
        block(slots)
    for slots in (1, 2):
        calc(slots)
    check_mixing()
