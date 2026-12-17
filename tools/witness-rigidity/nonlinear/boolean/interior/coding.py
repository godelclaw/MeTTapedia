"""Exact affine coding and validation for ternary Boolean indicators.

The calculations here use truth tables and modular elimination only.
The checks of small cases do not enter the proof.
"""
from collections import Counter
from itertools import product


def degree(t):
    t = t[:]
    for i in range(len(t).bit_length() - 1):
        for x in range(len(t)):
            if x >> i & 1:
                t[x] = (t[x] - t[x ^ (1 << i)]) % 3
    return max(x.bit_count() for x, v in enumerate(t) if v)


def sign(x):
    return 1 if x.bit_count() % 2 == 0 else -1


def model(n, points, show=False):
    points = sorted(points)
    table = [0] * (1 << n)
    for x in points:
        assert not table[x]
        table[x] = 1
    m = n - degree(table)
    w = len(points)
    assert w >= 1 << m
    if w >= 2 << m:
        return None

    # Store normalized columns in terms of physical input coordinates.
    pivots, formulas, chosen = {}, [], []
    for i in range(-1, n):
        row = [1] * w if i < 0 else [x >> i & 1 for x in points]
        coeff = [0] * (n + 1)
        coeff[i + 1] = 1
        for j in range(w):
            a = row[j]
            if not a:
                continue
            if j not in pivots:
                pivots[j] = ([x*a % 3 for x in row], [x*a % 3 for x in coeff])
                chosen.append(i + 1)
                f = [0] * (n + 1)
                f[i + 1] = 1
                break
            u, v = pivots[j]
            row = [(x-a*y) % 3 for x, y in zip(row, u)]
            coeff = [(x-a*y) % 3 for x, y in zip(coeff, v)]
        else:
            assert coeff[i + 1] == 1
            coeff[i + 1] = 0
            f = [-x % 3 for x in coeff]
        formulas.append(f)

    k = len(chosen)-1
    assert chosen[0] == 0 and m <= k <= m+3
    validator = [0] * (1 << k)
    for x in points:
        z = sum(((x >> (j-1)) & 1) << i for i, j in enumerate(chosen[1:]))
        values = [1] + [z >> i & 1 for i in range(k)]
        for i, f in enumerate(formulas):
            assert all(a == 0 or j in chosen for j, a in enumerate(f))
            assert sum(a*f[j] for a, j in zip(values, chosen)) % 3 == (
                1 if i == 0 else x >> (i-1) & 1)
        assert not validator[z]
        validator[z] = sign(x)*sign(z) % 3
    assert sum(bool(a) for a in validator) == w
    d = degree(validator)
    assert d == k-m
    if show:
        print(n, w, m, k, d, "used values", sorted(set(validator) - {0}))
    return k-m


def incidence():
    # If all four directions appear outside, saturation needs m=4.
    for m in range(5, 65):
        assert 4*(m-2) > 2*m
    # In the residual case, at m=4 classify splits of the four
    # dimensions between the empty cell and all nonempty cells.
    print("visible  hidden  empty-cell  products  total lower bound")
    for b in (1, 2, 3):
        h = 4-b
        empty = max(9, 16-(16 >> h))
        # For b=3 the four sides cannot all have rank at most one.
        min_side = 2 if b == 3 else 1
        cost = min(s + 1 + 2*(s < b) for s in range(min_side, min(b, 2)+1))
        total = empty+15+b+cost
        print(b, h, empty, cost, total)
        assert total >= 32


def run():
    counts = Counter()
    for n in range(5):
        for mask in range(1, 1 << (1 << n)):
            counts[n, model(n, (x for x in range(1 << n) if mask >> x & 1))] += 1
    print("exhaustive cases (bits, extra), None means outside interval")
    print(dict(counts))
    print("n weight m width degree")
    assert model(7, [127, 112, 76, 62, 61, 43, 23], True) == 3
    for m in (2, 4, 6, 8):
        pts = [x << 7 | y for x, y in product(range(1 << (m-2)),
                                              [127, 112, 76, 62, 61, 43, 23])]
        assert model(m+5, pts, True) == 3
    for m in (4, 6, 8):
        pts = [x << 5 | y for x, y in product(range(1 << m), [4, 11, 14, 23, 24, 30])
               if x.bit_count() % 3 == (m//2 + 1) % 3]
        assert len(pts) == (2 << m)-2
        assert model(m+5, pts, True) == 3
    incidence()


if __name__ == "__main__":
    run()
