"""Exact finite minimax checks with rational arithmetic."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import prod


def nodal(t):
    return [Q(1, prod(x - y for y in t if x != y)) for x in t]


def prices(t, u):
    c = nodal(t)
    return sum(a * u(x) for a, x in zip(c, t)) / sum(map(abs, c))


def fit(t, u, x):
    # Signed errors on the active nodes give an interpolant of degree <= len(t)-2.
    r = prices(t, u)
    c = nodal(t)
    adjusted = [u(y) - (r if a > 0 else -r) for a, y in zip(c, t)]
    assert sum(a * v for a, v in zip(c, adjusted)) == 0
    return sum(v * a * prod(x - z for z in t if z != y)
               for y, a, v in zip(t, c, adjusted))


def extremal(t):
    c = nodal(t)
    total = sum(map(abs, c))
    p = [(abs(a) + a) / total for a in c]
    q = [(abs(a) - a) / total for a in c]
    return p, q


def verify(s, k, u):
    t = max(combinations(s, k + 2), key=lambda a: abs(prices(a, u)))
    e = abs(prices(t, u))
    p, q = extremal(t)
    assert sum(p) == sum(q) == 1
    assert all(min(a, b) == 0 for a, b in zip(p, q))
    for j in range(k + 1):
        assert sum((a - b) * x ** j for x, a, b in zip(t, p, q)) == 0
    assert sum((a - b) * x ** (k + 1) for x, a, b in zip(t, p, q)) != 0
    assert abs(sum((a - b) * u(x) for x, a, b in zip(t, p, q))) == 2 * e
    assert max(abs(u(x) - fit(t, u, x)) for x in s) == e
    return t, e


def exhaustive():
    count = 0
    for s in (range(6), (0, 1, 3, 5, 6, 12)):
        for labels in product(range(2), repeat=len(s)):
            for k in range(len(s) - 1):
                verify(s, k, dict(zip(s, labels)).__getitem__)
                count += 1
    print(f"{count} binary statistics and degrees checked")


def example():
    s = (0, 1, 2, 6)
    u = lambda j: int(j > 0)
    t, e = verify(s, 2, u)
    assert t == s and e == Q(1, 5)
    assert extremal(t) == ([0, Q(24, 25), 0, Q(1, 25)], [Q(2, 5), 0, Q(3, 5), 0])
    # Mix the same uniform distribution halfway into each law.
    p, q = extremal(t)
    common = [Q(1, 4)] * 4
    left = [(a + c) / 2 for a, c in zip(p, common)]
    right = [(a + c) / 2 for a, c in zip(q, common)]
    variation = sum(abs(a - b) for a, b in zip(left, right)) / 2
    for labels in product(range(-1, 2), repeat=4):
        gap = abs(sum((a - b) * v for a, b, v in zip(left, right, labels)))
        expected = 2 * abs(prices(s, dict(zip(s, labels)).__getitem__)) * variation
        assert gap == expected
    for m in (6, 10, 20):
        t, e = verify(range(m + 1), 2, u)
        print(f"Counts 0 through {m}, k=2, active nodes {t}, error {e}")


if __name__ == "__main__":
    exhaustive()
    example()
