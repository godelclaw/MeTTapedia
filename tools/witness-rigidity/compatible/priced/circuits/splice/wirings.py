"""Exact controls for paired ports, with all collisions left in the sample."""

from collections import Counter
from itertools import permutations, product
from math import comb, factorial


def control(m, d):
    n = m * d
    wiring_count = factorial(n)
    subsets = [{i for i in range(2 * m) if (mask >> i) & 1} for mask in range(4**m)]
    crowded = [0] * len(subsets)
    collision_sum = duplicate_sum = low_density = 0
    models = set()
    for sigma in permutations(range(n)):
        ports = [(i // d, m + j // d) for i, j in enumerate(sigma)]
        counts = Counter(ports)
        edges = frozenset(counts)
        models.add(edges)
        colliding = sum(c * (c - 1) for c in counts.values())
        collision_sum += colliding
        duplicate_sum += n - len(edges)
        assert n - len(edges) <= colliding
        low_density += len(edges) < n
        for j, S in enumerate(subsets):
            internal = sum(u in S and v in S for u, v in ports)
            if not internal:
                assert len(S) <= m
            if internal > len(S):
                crowded[j] += 1
    assert (n - 1) * collision_sum == wiring_count * n * (d - 1) ** 2
    assert 0 < duplicate_sum < collision_sum
    assert low_density > 0 and (low_density == wiring_count) == (d > m)
    # Compare every event with the exact hypergeometric probability.
    for S, observed in zip(subsets, crowded):
        a = d * sum(v < m for v in S)
        b = d * len(S) - a
        numerator = sum(
            comb(b, j) * comb(n - b, a - j) for j in range(len(S) + 1, a + 1)
        )
        assert comb(n, a) * observed == wiring_count * numerator
        r = len(S) + 1
        if 2 * r <= n:
            assert observed * n**r <= wiring_count * comb(a, r) * (2 * b) ** r
    # Colors must separate both orientations and disjoint edges with a cross-edge.
    for edges in models:
        arcs = edges | frozenset((v, u) for u, v in edges)
        for reverse in (False, True):
            colors = {}
            for p in sorted(arcs, reverse=reverse):
                forbidden = {
                    color
                    for q, color in colors.items()
                    if set(q) & set(p) or any(t in arcs for t in product(p, q))
                }
                colors[p] = next(
                    c for c in range(2 * d * (2 * d + 2) + 1) if c not in forbidden
                )
            for color in set(colors.values()):
                group = {p for p in arcs if colors[p] == color}
                vertices = set().union(*group)
                assert len(vertices) == 2 * len(group)
                assert sum(u in vertices and v in vertices for u, v in edges) == len(
                    group
                )
    return wiring_count, len(models), sum(crowded)


def main():
    report = [control(m, d) for m, d in ((2, 2), (2, 3), (3, 2), (4, 2))]
    print(
        "wirings, distinct simple graphs, dense subset incidences",
        *[sum(col) for col in zip(*report)],
    )
    # The simple projection can lose too many edges. A port bijection by itself
    # never implies the desired density.
    m = 7
    edges = {(i // 100, m + i // 100) for i in range(m * 100)}
    assert len(edges) == m and 100 * len(edges) < 9998 * m
    for s in range(1, 201):
        assert s**s <= 4**s * factorial(s)
        for m in (1, s, 2 * s, 100000):
            assert comb(2 * m, s) * s**s <= (8 * m) ** s


if __name__ == "__main__":
    main()
