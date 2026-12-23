"""Direct rule enumeration and exact integer checks for the two-scale estimates."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb


def four():
    pts = range(4)
    edges = tuple(combinations(pts, 2))

    def d(x, y):
        return 0 if x == y else 1 + (x // 2 != y // 2)

    def e(y, v):
        return 0 if y == v else d(y, v) + 1

    def graph(f):
        return sum(1 << (4*x + f[x]) for x in pts)

    def reverse(g):
        return sum(1 << (4*g[y] + y) for y in pts)

    def at(f, a):
        return all(d(x, u) > a or e(f[x], f[u]) <= a for x, u in edges)

    maps = tuple(product(pts, repeat=4))
    alone = {a: tuple(graph(f) for f in maps if at(f, a)) for a in (1, 2)}
    joint = tuple(graph(f) for f in maps if all(at(f, a) for a in (1, 2)))
    dual = [(reverse(g), frozenset(x//2 for x in g)) for g in maps
            if all(g[y] == g[v] or d(g[y], g[v]) < e(y, v) for y, v in edges)]
    assert all((f & g).bit_count() == 1 for f in joint for g, _ in dual)

    def ok(family, b):
        return any(f & b == f for f in family)

    histogram = Counter()
    failures = Counter()
    for b in range(65536):
        feasible = ok(joint, b)
        supports = [s for g, s in dual if g & b == 0]
        assert feasible == (not supports)
        histogram[ok(alone[1], b), ok(alone[2], b), feasible] += 1
        for s in ({0}, {1}, {0, 1}):
            collapsed = any(t <= s for t in supports)
            failures[tuple(sorted(s))] += collapsed
            rows = sum(0xff << (8*i) for i in s)
            assert collapsed == (not ok(joint, b | (65535 ^ rows)))
    for s, count in failures.items():
        assert Fraction(count, 65536) == (1 - (1 - Fraction(3, 4)**2)**len(s))**2
    assert histogram[True, True, False] == 3136
    print("All 65536 tables, 196608 restrictions, 3136 separate-only successes")


def risk():
    # Bound powers in the direction that increases the risk. Floor and ceiling
    # are taken by exact integer division. No floating-point powers enter the check.
    p, q, r, k = 10240, 1024, 20, 170
    miss = Fraction(3, 4)**r
    grid = 2**64
    survival = (1-miss)**k
    rounded_down = Fraction(int(survival * grid), grid)
    assert 0 < rounded_down <= survival
    small = comb(p, k) * (1-rounded_down)**q
    wide = (2*p*Fraction(1, 2)**r)**q
    # p = 10*q. Round a single factor up and then take its tenth power.
    block = (1-miss)**q
    rounded_up = Fraction(int(block * grid)+1, grid)
    assert block <= rounded_up < 1 and p == 10*q
    joint = q * rounded_up**10
    assert small < Fraction(1, 2**48)
    assert wide < Fraction(1, 2**48)
    assert joint + small + wide < Fraction(1, 2**36)
    print("20480 rows, 20480 columns, k = 170 pairs, total exceptional probability below 2^-36")


if __name__ == "__main__":
    four()
    risk()
