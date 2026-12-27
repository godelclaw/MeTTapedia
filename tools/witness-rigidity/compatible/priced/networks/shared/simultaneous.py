"""Direct tests of simultaneous acceptance, weighted lifts and sharing."""

from fractions import Fraction
from itertools import product
from math import prod


def rank(rows, p):
    pivots = {}
    for row in rows:
        v = list(row) if p else list(map(Fraction, row))
        for i in range(len(v)):
            z = v[i] % p if p else v[i]
            if not z:
                continue
            if i not in pivots:
                inv = pow(z, -1, p) if p else 1 / z
                pivots[i] = [x * inv % p if p else x * inv for x in v]
                break
            v = [a - z * b for a, b in zip(v, pivots[i])]
    return len(pivots)


def faces(n):
    for bits in range(1 << (1 << n)):
        f = [t for t in range(1 << n) if (bits >> t) & 1]
        if all((t ^ (1 << j)) in f for t in f for j in range(n) if t >> j & 1):
            yield f


def price(q, f, antichain=False):
    offers = [
        xs
        for xs in product(*(range(-1, r) for r in q))
        if sum((x >= 0) << i for i, x in enumerate(xs)) in f
    ]

    def test(x, y):
        return x >= 0 and y >= 0 and (x == y if antichain else x <= y)

    return [
        [int(any(test(x, y) for x, y in zip(xs, ys))) for ys in offers] for xs in offers
    ]


def local():
    total = 0
    for f, q, p, order in product(
        faces(3), [(1, 1, 1), (2, 2, 2), (1, 2, 3)], [0, 2, 3, 5], [True, False]
    ):
        expected = sum(prod(r for i, r in enumerate(q) if t >> i & 1) for t in f if t)
        assert rank(price(q, f, order), p) == expected
        total += 1
    assert total == 480
    print("Budget tables", total)


def weighted():
    # Rectangular and signed, with a true change of rank in characteristic two.
    a = [[1, 1], [-1, 1], [0, 2]]
    b = [[1, 0, 1], [0, 1, 2]]

    def options(x, y, f):
        return [
            (i, j)
            for i in range(-1, x)
            for j in range(-1, y)
            if (int(i >= 0) + 2 * (j >= 0)) in f
        ]

    def read(m, i, j):
        return m[i][j] if min(i, j) >= 0 else 0

    total = 0
    for f in faces(2):
        X, Y = options(3, 2, f), options(2, 3, f)
        for coeff in product([0, 1, -2], repeat=4):
            w, x, y, z = coeff

            def eval_pair(i, j, k, l):
                u = read(a, i, k)
                v = read(b, j, l)
                return w + x * u + y * v + z * u * v

            table = [[eval_pair(i, j, k, l) for k, l in Y] for i, j in X]
            for p in (0, 2, 3, 5):
                r, s = rank(a, p), rank(b, p)
                expected = sum(
                    d
                    for t, d in enumerate([1, r, s, r * s])
                    if t in f and (coeff[t] % p if p else coeff[t])
                )
                if not f:
                    assert not table and expected == 0
                else:
                    assert rank(table, p) == expected
                total += 1
    assert total == 1944
    print("Weighted lifts", total)


def sharing():
    # Arbitrary overlap of two tests on exactly the same input bits.
    trials = 0
    for a, b in product(product(range(2), repeat=4), repeat=2):
        f = {0, 1, 2}
        if any(x and y for x, y in zip(a, b)):
            f.add(3)

        def panel(v):
            return [v[:2], v[2:]]

        for p in (0, 2, 3):
            r = rank(panel(a), p)
            s = rank(panel(b), p)
            v = rank(panel([x | y for x, y in zip(a, b)]), p)
            assert v <= r + s + (r * s if 3 in f else 0)
            trials += 1
    assert trials == 768
    # Forbid omission on both sides. The seven-dimensional example collapses.
    assert rank(price((2, 2), [0, 1, 2, 3]), 0) == 8
    assert rank(price((2, 2), [3]), 0) == 2
    assert rank(price((1, 1, 1), [7]), 0) == 1
    assert rank(price((1, 1, 1), range(8)), 0) == 7
    print("Shared inputs", trials)


if __name__ == "__main__":
    local()
    weighted()
    sharing()
