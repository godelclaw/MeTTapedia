"""Directly construct translation orbits and check every prefix."""

from collections import Counter
from itertools import combinations, product

from torsion import grid


def move(s, x, u):
    return s*((x//s + u//s) % s) + (x+u) % s


def check(s, d, k, r):
    square = s*s
    pts = range(square)
    hits = grid(s, d)
    palette = [frozenset(t) for t in combinations(pts, k)
               if len(set().union(*(hits[x] for x in t))) == s*d]
    stock = set(product(palette, repeat=r))
    total = len(stock)
    degree = [Counter() for _ in range(r)]
    sizes = Counter()
    n = 0
    while stock:
        first = next(iter(stock))
        orbit = {tuple(frozenset(move(s, x, u) for x in block) for block in first)
                 for u in pts}
        assert orbit <= stock and len(orbit) <= square
        stock -= orbit
        sizes[len(orbit)] += 1
        for row in orbit:
            n += 1
            for marginal, block in zip(degree, row):
                marginal.update(block)
                assert max(marginal.values())*square <= (n+square)*k
        for marginal in degree:
            assert len(marginal) == square
            assert len(set(marginal.values())) == 1
    assert n == total
    labels = [i % (d*s) for i in range(n)]
    directions = Counter()
    load = Counter()
    for i, y in enumerate(labels, 1):
        a, b = divmod(y, s)
        directions[a] += 1
        load.update(x for x in pts if (a, b) in hits[x])
        w = (i+d*s-1)//(d*s)
        assert max(directions.values()) <= s*w
        assert max(load.values()) <= d*w
    print(s, d, k, r, "prefixes", total, "orbit sizes", sorted(sizes.items()))


if __name__ == "__main__":
    check(3, 2, 3, 3)
    check(3, 3, 5, 2)
    check(4, 2, 4, 2)
