"""Direct enumerations for collision accounting, inclusion probabilities and matching counts."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, factorial


def edge_ids(mask, m):
    return [e for e in range(m) if mask >> e & 1]


def round_step(live, held, marks, edges):
    offered = [e for e in edge_ids(marks, len(edges)) if not edges[e] & ~live]
    chosen = [e for e in offered if all(e == f or not edges[f] & edges[e] for f in offered)]
    rest = live
    for e in offered:
        rest &= ~edges[e]
    for e in chosen:
        held |= 1 << e
    return rest, held


def experiment(n, edges, p, rounds):
    k, m = edges[0].bit_count(), len(edges)
    d = sum(e & 1 for e in edges)
    values = Counter({(2**n - 1, 0): Q(1)})
    weights = [p**x.bit_count()*(1-p)**(m-x.bit_count()) for x in range(2**m)]
    for t in range(1, rounds+1):
        next_values = Counter()
        for (live, held), pr in values.items():
            for x, px in enumerate(weights):
                next_values[round_step(live, held, x, edges)] += px*pr
        values = next_values
        assert sum(values.values()) == 1
        waste = Q(0)
        for (live, held), pr in values.items():
            assert all(not edges[e] & edges[f] for e, f in combinations(edge_ids(held, m), 2))
            assert all(not edges[e] & live for e in edge_ids(held, m))
            waste += pr*(n - live.bit_count() - k*held.bit_count())
        assert 0 <= waste <= t*n*k*(d*p)**2
        for a in range(2**m):
            prob = sum(pr for (_, held), pr in values.items() if not a & ~held)
            assert prob <= (t*p)**a.bit_count()
    return 2**(m*rounds), rounds * 2**m


def exact(k, n, size):
    # Every edge of the complete k-partite k-graph chooses one from each part.
    return comb(n, size)**k * factorial(size)**(k-1)


def tiny(k, n):
    edges = list(product(range(n), repeat=k))
    for l in range(n+1):
        count = sum(all(len({e[i] for e in family}) == l for i in range(k))
                    for family in combinations(edges, l))
        assert count == exact(k, n, l)


if __name__ == "__main__":
    graphs = [(3, [3, 5, 6]*2), (4, [3, 5, 9, 6, 10, 12]),
              (7, [sum(1 << ((i+j) % 7) for j in (0, 1, 3)) for i in range(7)]),
              (3, [1, 2, 4])]
    counts = [experiment(n, edges, p, 3) for n, edges in graphs
              for p in (Q(1, 20), Q(1, 5))]
    print(sum(a for a, _ in counts), "weighted histories", sum(b for _, b in counts), "inclusion tests")
    for k in range(2, 5):
        for n in (2, 3):
            tiny(k, n)
    checks = 0
    for k in range(2, 6):
        for n in (2048, 4096):
            for eta in (Q(1, 2), Q(1, 4)):
                l = int((1-eta)*n)
                degree = n**(k-1)
                bound = (degree*(eta/8)**k)**l/2
                assert 1 < bound <= exact(k, n, l)
                checks += 1
    print(checks, "large complete partite comparisons")
