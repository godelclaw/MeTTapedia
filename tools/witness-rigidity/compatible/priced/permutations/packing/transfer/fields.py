"""Direct tests on permutation arrays, including zero masks and cancellation."""

from pathlib import Path
from random import Random
from math import prod
from itertools import permutations
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from packing import mat, sign, size  # noqa: E402


def rank(rows, p):
    basis = {}
    for row in rows:
        v = [x % p for x in row]
        for j in range(len(v)):
            x = v[j]
            if not x:
                continue
            if j in basis:
                v = [(a - x * b) % p for a, b in zip(v, basis[j])]
            else:
                basis[j] = [(y * pow(x, -1, p)) % p for y in v]
                break
    return len(basis)


def table(a, u):
    return [[prod(u[i][j] for i, j in enumerate(s)) for s in row] for row in a]


def checks(k, p):
    a = list(mat(k))
    n = size(k)
    target = [[sign(s) for s in line] for line in a]
    r = rank(target, p)
    assert r == (1 if p == 2 else 6**k)
    assert rank(table(a, [[1] * n] * n), p) == 1
    if p == 2:
        assert all(sign(s) % 2 == 1 for s in permutations(range(n)))
    rng = Random(100 * k + p)
    obs = set()
    for _ in range(24):
        u = [[rng.randrange(p) for _ in range(n)] for _ in range(n)]
        for zero in range(2):
            if zero:
                u[0] = [0] * n
            b = rank(table(a, u), p)
            assert b <= 4**k and (not zero or b == 0)
            obs.add(b)
    special = [[1 + (2 * i + 1) * (j + 1) for j in range(n)] for i in range(n)]
    b = rank(table(a, special), p)
    assert b <= 4**k
    if p == 101:
        assert b == 4**k
    print(k, p, r, b, sorted(obs))


def cancellation(p):
    # The difference between products for 1+t*u and 1, divided by t,
    # specializes at zero to the sum of the selected entries of u.
    k = 2
    n = size(k)
    u = [[1 + i**2 * j + j**3 * i for j in range(n)] for i in range(n)]
    a = list(mat(k))

    def coefficient(s):
        coeff = [1]
        for i, j in enumerate(s):
            coeff = [(v + u[i][j] * w) % p for v, w in zip(coeff + [0], [0] + coeff)]
        assert coeff[0] == 1
        assert coeff[1] == sum(u[i][j] for i, j in enumerate(s)) % p
        return coeff[1]

    b = rank([[coefficient(s) for s in line] for line in a], p)
    assert b <= 2 * 4**k
    print("After pole cancellation", p, b)


if __name__ == "__main__":
    print("Slots, characteristic, sign rank, special edge rank, random edge ranks")
    for p in (2, 3, 5, 7, 101):
        for k in (1, 2):
            checks(k, p)
        cancellation(p)
