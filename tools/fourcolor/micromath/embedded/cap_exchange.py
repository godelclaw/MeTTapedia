"""Physical controls for the protected path at a pentagon.

Four concentric cycles have lengths k, k+m, 2m and m. The numbers of
ports between successive spokes of the inner two cycles can vary. The
middle interface has m wires. Only the two alternating phases on each
of the outer two cycles are free for a given inner mark.
"""

from collections import Counter
from itertools import combinations, pairwise, product

import networkx as nx

from augment import check, edge, geometry, remainder, short_separators


def disk(gaps):
    k, m = len(gaps), sum(gaps)
    check(k % 2 == 1 and k >= 5 and gaps[0] == 1 and m >= 6 and m % 2 == 0)
    check(min(gaps) >= 1)
    g = nx.Graph()
    cycles = []
    for n in (k, k + m, 2*m, m):
        cycles.append(tuple(range(len(g), len(g) + n)))
        nx.add_cycle(g, cycles[-1])
    c, d, b, t = cycles
    spoke = [0]
    for width in gaps[:-1]:
        spoke.append(spoke[-1] + width + 1)
    ports = [v for i, v in enumerate(d) if i not in spoke]
    f = {edge(c[i], d[j]) for i, j in enumerate(spoke)}
    f.update(edge(v, b[2*i]) for i, v in enumerate(ports))
    f.update(edge(v, b[2*i+1]) for i, v in enumerate(t))
    g.add_edges_from(sorted(f))
    check(nx.is_perfect_matching(g, f))
    check(set(map(frozenset, nx.connected_components(remainder(g, f)))) == set(map(frozenset, cycles)))
    return g, cycles, f


def alternate(cycle, start):
    n = len(cycle)
    return {edge(cycle[(start+i) % n], cycle[(start+i+1) % n]) for i in range(0, n-1, 2)}


def verify(gaps):
    g, (c, d, b, t), f = disk(gaps)
    dual = geometry(g)
    cuts = short_separators(g, dual)
    check(all(length == 5 and sizes[0] == 5 for length, sizes in cuts))
    check(not any(nx.triangles(g).values()))
    check(all(len(set(g[i]) & set(g[j])) <= 1 for i, j in combinations(g, 2)))
    x, y, a, r, s = c[0], d[0], d[1], c[1], d[2]
    choices = Counter()
    for i, j in product(range(2), repeat=2):
        phases = alternate(b, i) | alternate(t, j)
        mark = edge(x, y)
        h = phases | {mark} | alternate(c, 1) | alternate(d, 1)
        check(nx.is_perfect_matching(g, h) and h & f == {mark})
        old = remainder(g, h)
        if nx.has_path(old, x, y):
            check(nx.is_bipartite(old))
            choices['direct'] += 1
            continue
        outside = nx.node_connected_component(old, y)
        check(outside.isdisjoint(c) and a in outside)
        old.remove_edge(y, a)
        path = nx.shortest_path(old, y, a)
        # Reuse the same exterior. The new partner changes only the
        # first cycle and three consecutive vertices of the second.
        pivot = edge(r, s)
        new = phases | {pivot} | alternate(c, 2) | alternate(d, 3)
        check(nx.is_perfect_matching(g, new) and new & f == {pivot})
        patch = set(c) | {y, a, s}
        check(all(set(e) <= patch for e in h ^ new))
        after = remainder(g, new)
        check(all(after.has_edge(u, v) for u, v in pairwise([r, x, *path, s])))
        check(nx.is_bipartite(after))
        choices['pivot'] += 1
    check(choices == Counter(direct=2, pivot=2))
    return len(g), max(dict(dual.degree).values()), choices


if __name__ == '__main__':
    for gaps in ((1, 1, 1, 1, 2), (1, 2, 1, 2, 2), (1, 4, 3, 5, 1, 2, 2)):
        print(gaps, verify(gaps))
