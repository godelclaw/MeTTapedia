"""Exact integer checks for selector and witness measurement bounds."""

from itertools import combinations, product
from math import comb


def coefficients(m, a):
    row = [1]
    for cap in [1] * m + [2] * a:
        out = [0] * (len(row) + cap)
        for i, count in enumerate(row):
            for j in range(cap + 1):
                out[i + j] += count
        row = out
    return row


def compare():
    for m in range(7):
        for a in range(5):
            direct = [0] * (m + 2 * a + 1)
            for powers in product(*([range(2)] * m + [range(3)] * a)):
                direct[sum(powers)] += 1
            assert coefficients(m, a) == direct
            if a == 0:
                assert direct == [comb(m, i) for i in range(m + 1)]
    assert 64**62 > 3**31 * 33**62 * 32**2
    assert 12**8 * 36**4 > 7**8 * 6**2 * 43**4
    for m in (64, 128, 256, 512, 1024):
        k = m // 2

        def first(rates):
            return next(i for i, count in enumerate(rates) if count >= 2**m)

        old = first(3**k * (1 + (m+2)**2)**r for r in range(m + 1))

        def minimum(a):
            sizes = coefficients(m, a)
            return first(3**(k-a) * sum(sizes[:2*r+1]) for r in range(m + 1))

        print(m, old, minimum(0), minimum(k))


def controls():
    # A sign sample of size six in four dimensions needs degree two.
    points = [tuple(1 if i in s else -1 for i in range(4))
              for s in combinations(range(4), 2)]
    assert len(points) > 1 + 4
    for x, y in product(points, repeat=2):
        quad = sum((a-b)**2 for a, b in zip(x, y)) % 3
        measured = (-2 * sum(a*(b-a) for a, b in zip(x, y))) % 3
        assert quad == measured
        assert (1 - measured**2) % 3 == int(x == y)
    # A legal pair is equivalent to x(t-x) being a square.
    for t, x in product(range(3), repeat=2):
        assert (t != 0 or x == 0) == any((x*(t-x)-w*w) % 3 == 0 for w in range(3))
    # At x=1 the affine choice w=1-t is valid for both signs.
    for t in (1, -1):
        assert (t-1-(1-t)**2) % 3 == 0
    # In the shifted coordinates each pure reading is -d_i^2.
    # A sum of two squares detects zero. Three can cancel.
    for m in range(1, 10):
        for d in product(range(3), repeat=m):
            readings = [sum(x*x for x in d[i:i+2]) % 3 for i in range(0, m, 2)]
            assert (not any(readings)) == (not any(d))
    assert (1**2 + 1**2 + 1**2) % 3 == 0


if __name__ == "__main__":
    controls()
    compare()
