"""Exhaust variable sets, alphabets and filters, then check dimension bounds."""
from itertools import combinations, product
from math import comb


def masks(n):
    return [frozenset(s) for k in range(n + 1) for s in combinations(range(n), k)]


def exposed(points, free):
    fibers = {}
    for y in points:
        key = tuple(v for i, v in enumerate(y) if i not in free)
        fibers.setdefault(key, []).append(y)
    return {f[0] for f in fibers.values() if len(f) == 1}


def check_cubes():
    count = 0
    for q, n in [(2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 2), (4, 2)]:
        universe = list(product(range(q), repeat=n))
        subsets = masks(n)
        for bits in range(1 << len(universe)):
            points = [y for i, y in enumerate(universe) if bits >> i & 1]
            by_size = [set() for _ in range(n + 2)]
            for free in subsets:
                private = exposed(points, free)
                assert len(private) <= q**(n - len(free))
                by_size[len(free)].update(private)
            for k in range(n + 1):
                assert by_size[k + 1] <= by_size[k]
                assert len(by_size[k]) <= comb(n, k) * q**(n - k)
                count += 1
    return count


def check_bounds():
    checked = 0
    for e in [1, 2, 10, 10000, 10008, 10032, 800010000, 10**80]:
        r = (800*e - 1).bit_length()
        m = 200*r
        p = 2**m
        c = 2 + 100*r + p*(1 + 3*m)
        assert p <= (1600*e)**200
        for g in [0, 1, 2, 3, 9, 12, 21, 33]:
            for n in {max(1, g*e), g*e + 1, (g + 1)*e - 1} - {0}:
                t = n//e + 1
                a = 100*n
                assert comb(a, t) <= (400*e)**t
                assert comb(a, t) * 2**(t-1) < 2**(r*t)
                variables = 1 + a*r + n*p*(m + 1)
                clauses = 1 + n + n*p*(1 + 3*m)
                size = clauses*3*(1 + (variables - 1).bit_length())
                assert variables <= clauses <= c*n
                assert size <= c*n*3*(1 + (c - 1).bit_length() + (n - 1).bit_length())
                assert 8*(variables + 2)*(size + 1) <= size**2
                checked += 1
    return checked


if __name__ == "__main__":
    print("column and threshold checks", check_cubes())
    print("dimension checks", check_bounds())
