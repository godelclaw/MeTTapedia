"""Generate and independently check the Petersen integral equivalence.

The default report only needs the Python standard library. The --lean
option prints base expansions, least significant digit first by rows.
"""

import sys
from copy import deepcopy

from petersen import supports
from spoke_tables import pack


def identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def transpose(m):
    return [list(row) for row in zip(*m)]


def mul(a, b):
    return [[sum(x * y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def add(m, i, j, factor):
    m[i] = [x + factor * y for x, y in zip(m[i], m[j])]


def swap(m, i, j):
    m[i], m[j] = m[j], m[i]


def diagonalize(m):
    """Maintain a = u m vᵀ and p uᵀ = q vᵀ = 1. Square integer input."""
    a = deepcopy(m)
    n = len(m)
    u, v, p, q = (identity(n) for _ in range(4))
    for k in range(n):
        tail = range(k, n)
        while True:
            # Favour a small pivot in a sparse row and column.
            row = [sum(bool(x) for x in r[k:]) for r in a]
            col = [sum(bool(x) for x in r[k:]) for r in transpose(a)]
            best = min(((abs(a[i][j]), row[i] * col[j], i, j)
                        for i in tail for j in tail if a[i][j]), default=None)
            if best is None:
                break
            _, _, i, j = best
            for b in a, u, p:
                swap(b, i, k)
            a = transpose(a)
            for b in a, v, q:
                swap(b, j, k)
            a = transpose(a)
            if a[k][k] < 0:
                for b in a, u, p:
                    add(b, k, k, -2)
            d = a[k][k]
            for trans, inv in ((u, p), (v, q)):
                for i in range(k + 1, n):
                    c = -(a[i][k] // d)
                    add(a, i, k, c)
                    add(trans, i, k, c)
                    add(inv, k, i, -c)
                a = transpose(a)
            if any(a[i][k] or a[k][i] for i in range(k + 1, n)):
                continue
            bad = next((i for i in tail if any(a[i][j] % d for j in tail)), None)
            if bad is None:
                break
            add(a, k, bad, 1)
            add(u, k, bad, 1)
            add(p, bad, k, -1)
    return u, transpose(v), transpose(p), q, a


def matrices():
    m = [[int(j in s) for j in range(30)] for s in supports]
    u, v, p, q, d = diagonalize(m)
    assert mul(u, p) == mul(v, q) == identity(30)
    assert mul(mul(u, m), v) == d
    assert mul(mul(p, d), q) == m
    diag = [1] * 24 + [5, 5, 10, 0, 0, 0]
    assert d == [[diag[i] if i == j else 0 for j in range(30)] for i in range(30)]
    return dict(cut=m, leftOp=u, rightOp=v, leftInv=p, rightInv=q, middle=mul(u, m))


def encode(a):
    flat = sum(a, [])
    shift = -min(flat)
    b = max(flat) + shift + 1
    return b, shift, pack([v + shift for v in flat], b)


if __name__ == "__main__":
    for name, a in matrices().items():
        b, shift, z = encode(a)
        if sys.argv[1:] == ["--lean"]:
            print(f"def {name} := unpack 30 {b} {shift}\n  {z}\n")
        else:
            print(name, "range", -shift, b - 1 - shift, "digits", len(str(z)))
