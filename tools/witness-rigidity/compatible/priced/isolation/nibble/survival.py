"""Directly enumerate live sets and mark histories. Fractions are exact."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import prod


def masks(n):
    return range(1 << n)


def bit(i):
    return 1 << i


def weight(x, p, n):
    t = x.bit_count()
    return p**t * (1-p)**(n-t)


def enumerate_round(n, edges, h, p):
    stars = [sum(bit(j) for j, e in enumerate(edges) if bit(v) & e) for v in range(n)]
    d, k = stars[0].bit_count(), edges[0].bit_count()
    assert all(x.bit_count() == d for x in stars)
    assert all(e.bit_count() == k for e in edges)
    cutoff = max(1, 2*(k-1))
    tests = [s for s in masks(n) if s.bit_count() <= cutoff]
    codeg = max((x & y).bit_count() for x, y in combinations(stars, 2))
    offers = [weight(x, p, len(edges)) for x in masks(len(edges))]
    after = Counter()
    direct = Counter()
    variance = Counter()
    for live in masks(n):
        wl = weight(live, h, n)
        active = sum(bit(j) for j, e in enumerate(edges) if not e & ~live)
        for marks, wm in enumerate(offers):
            rest = live
            for j, e in enumerate(edges):
                if marks & active & bit(j):
                    rest &= ~e
            after[rest] += wm*wl
        for s in tests:
            if not s & ~live:
                risk = sum(bool(s & e and active & bit(j)) for j, e in enumerate(edges))
                direct[s] += wl*(1-p)**risk
        for v in range(n):
            links = sum(bool(e & bit(v)) and not e & ~live & ~bit(v) for e in edges)
            variance[v] += wl*(Q(links, d)-h**(k-1))**2
    assert sum(after.values()) == 1
    assert all(x <= Q(k*codeg, d) for x in variance.values())
    for s in tests:
        assert direct[s] == sum(w for live, w in after.items() if not s & ~live)
    return 2**(n+len(edges)), len(tests)


def parity():
    # One center and three disjoint links, each of size two.
    # All third-order marginals agree. Marked-edge deletion separates them.
    blocks = [0b0000110, 0b0011000, 0b1100000]
    common = [x for x in masks(7) if len({(x & b).bit_count() % 2 for b in blocks}) == 1]
    for s in masks(7):
        if s.bit_count() < 4:
            assert sum(not s & ~x for x in common) * 2**s.bit_count() == len(common)

    def center(family):
        return sum(prod(Q(1, 2) for b in blocks if not b & ~x)
                   for x in family if x & 1) / len(family)

    a, b = center(masks(7)), center(common)
    assert a != b
    print("survival of the center", a, b)


if __name__ == "__main__":
    graphs = [(3, [3, 5, 6]*2), (4, [bit(i)+bit(j) for i, j in combinations(range(4), 2)]),
              (7, [sum(bit((i+j) % 7) for j in (0, 1, 3)) for i in range(7)]),
              (3, [1, 2, 4])]
    counts = [enumerate_round(n, edges, h, p) for n, edges in graphs
              for h, p in [(Q(1, 2), Q(1, 3)), (Q(2, 3), Q(1, 4))]]
    print(sum(a for a, _ in counts), "histories", sum(b for _, b in counts), "survival tests")
    parity()
