"""Exact integer and rational checks for lifting moments to joint label laws."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import comb, prod


def nodal(s):
    c = [Q(1, prod(a - b for b in s if b != a)) for a in s]
    total = sum(map(abs, c))
    return [(abs(b) + b) / total for b in c], [(abs(b) - b) / total for b in c]


def random_names(m, s, p):
    def weight(x):
        j = x.bit_count()
        return p[s.index(j)] / comb(m, j) if j in s else 0
    return [weight(x) for x in range(1 << m)]


def project(row, mask):
    c = Counter()
    for x, v in enumerate(row):
        if v:
            c[x & mask] += v
    return c


def check(m, s):
    k = len(s) - 2
    p, q = nodal(s)
    a, b = random_names(m, s, p), random_names(m, s, q)
    assert sum(a) == sum(b) == 1
    for j in range(k + 2):
        moments = sum((x - y) * v ** j for v, x, y in zip(s, p, q))
        assert (moments == 0) == (j <= k)
    # Symmetry makes all size-j restrictions equivalent. Check every mask here.
    for mask in range(1 << m):
        j = mask.bit_count()
        if j > k + 1:
            continue
        left = project(a, mask)
        right = project(b, mask)
        assert (left == right) == (j <= k)
        assert left[mask] == sum(w * Q(comb(v, j), comb(m, j)) for v, w in zip(s, p))
    if s == (*range(k + 1), m):
        assert a[-1] * b[-1] == 0 and a[-1] + b[-1] > 0
        if k == 2:
            assert abs(a[0] - b[0]) == Q(m - 2, 2 * (m - 1))


def sharp(m, k):
    faces = [x for x in range(1 << m) if x.bit_count() == k]
    routes = [{i for i, t in enumerate(faces) if not t >> a & 1} for a in range(m)]
    assert len(faces) == comb(m, k)
    assert all(len(route) == comb(m - 1, k) for route in routes)
    for i, face in enumerate(faces):
        seen = set().union(*(route for j, route in enumerate(routes) if face >> j & 1))
        assert set(range(len(faces))) - seen == {i}


if __name__ == "__main__":
    cases = 0
    for m in range(1, 7):
        for k in range(m):
            sharp(m, k)
            for s in combinations(range(m + 1), k + 2):
                check(m, s)
                cases += 1
    print(cases, "spectra, all restrictions through the first unequal order")
    for m in (3, 4, 6, 10, 100):
        p, q = nodal((0, 1, 2, m))
        print(m, "names, difference", abs(p[0] - q[0]), "positions", comb(m, 2),
              "reads per name", comb(m - 1, 2))
