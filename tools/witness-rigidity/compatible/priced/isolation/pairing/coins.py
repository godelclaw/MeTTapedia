"""Independent finite tests for the collision criterion and the common sign table."""

from itertools import combinations, permutations, product
from math import comb


def collisions():
    # Two distinct points. For each unordered pair of groups, either
    # identify their reports at the points in both orders, or separate them.
    groups = range(5)
    edges = list(combinations(groups, 2))
    no_triangle = bipartite = 0
    for bits in product(range(2), repeat=len(edges)):
        graph = {e for e, b in zip(edges, bits) if b}
        odd = any(all(tuple(sorted((u, v))) in graph
                      for u, v in zip(route, route[1:] + route[:1]))
                  for route in pentagons)
        triangle = any(set(combinations(t, 2)) <= graph
                       for t in combinations(groups, 3))
        no_triangle += not triangle

        def possible(t):
            # Two actual directed costs. Test both sums for positivity.
            up = [13 if a else -12 for a in t]
            down = [-9 if a else 10 for a in t]
            return all(up[i]+up[j] > 0 and down[i]+down[j] > 0 for i, j in graph)

        ok = any(possible(t) for t in product(range(2), repeat=5))
        assert ok == (not odd and not triangle)
        bipartite += ok
    assert no_triangle > bipartite
    print("graphs, triangle-free, bipartite", 2**len(edges), no_triangle, bipartite)


def correlated():
    points = range(5)
    pairs = list(combinations(points, 2))
    # Strong correlation across groups is allowed. The third orientation
    # depends on the point pair, the first two are complementary.
    masks = [0, (1 << len(pairs))-1,
             sum(1 << j for j, (p, q) in enumerate(pairs) if (p+q) % 2)]
    events = []
    for group in masks:
        for subset in combinations(points, 4):
            support = sum(1 << pairs.index(t) for t in combinations(subset, 2))
            events.append({x for x in range(1 << len(pairs))
                           if not (x ^ group) & support})
            assert len(events[-1]) == 2**(len(pairs)-comb(4, 2))
    total_bad = len(set().union(*events))
    assert 0 < total_bad < sum(map(len, events)) < 2**len(pairs)
    print("tables, rejected, sum of bad counts", 2**len(pairs), total_bad, sum(map(len, events)))


def counts():
    for d in [*range(1, 33), 64, 100, 128]:
        q, k = 2**d, 6*d+2
        a = q*comb(q**3, k)
        b = 2**(d*(1+3*k))
        assert a <= b < 2**comb(k, 2)
        assert comb(k, 2)-d*(1+3*k) == 2*d+1
    print("counting bound checked at 35 field sizes")


if __name__ == "__main__":
    pentagons = [(0,) + t for t in permutations(range(1, 5)) if t[0] < t[-1]]
    collisions()
    correlated()
    counts()
