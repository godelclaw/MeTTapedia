"""Two cubic spheres where an even corner blocks every overlap cover.

Use an old vertex for a large face. Replace each triangle by a
triangle of edge incidences. Match the incidences across old edges.
"""

from collections import Counter
from itertools import combinations

import networkx as nx

from augment import check, edge, geometry, short_separators
from phase_barriers import single
from site_orbit import dual


def extend(seed):
    h = nx.empty_graph(len(seed))
    opposite = {}
    for t in combinations(sorted(seed), 3):
        if seed.subgraph(t).size() != 3:
            continue
        row = []
        for e in combinations(t, 2):
            x = len(h)
            h.add_edges_from((x, u) for u in e)
            if e in opposite:
                h.add_edge(opposite.pop(e), x)
            else:
                opposite[e] = x
            row.append(x)
        nx.add_cycle(h, row)
    check(not opposite)
    return h


def alternate_block(h, u, v):
    # The two common neighbours are the shared corners. At one of
    # these corners its remaining neighbours form an odd-length path.
    roots = set(h[u]) & set(h[v])
    check(len(roots) == 2)
    a = max(roots, key=h.degree)
    path = h.subgraph(set(h[a]) - {u, v})
    check(nx.is_tree(path) and max(dict(path.degree()).values()) == 2)
    check(path.size() % 2 == 1)
    ends = {x for x in path if path.degree(x) == 1}
    check(len(ends & set(h[u])) == len(ends & set(h[v])) == 1)
    check(ends <= set(h[u]) | set(h[v]))
    return tuple(sorted(h.degree(i) for i in roots))


def colour(h, low):
    p = {i: 0 for i in h if i not in low}

    def extend_low():
        if len(p) == len(h):
            return True
        options = [(set(range(1, 4)) - {p[j] for j in h[i] if j in p}, i)
                   for i in sorted(low - p.keys())]
        allowed, i = min(options, key=lambda a: len(a[0]))
        for c in sorted(allowed):
            p[i] = c
            if extend_low():
                return True
            del p[i]
        return False

    check(extend_low() and all(p[i] != p[j] for i, j in h.edges))
    return p


def replay(seed, n, k):
    source = extend(seed)
    rows = tuple(tuple(j for j in sorted(source[i]) if j > i) for i in source)
    g = dual(rows)
    h = geometry(g)
    check(len(g) == n and nx.is_isomorphic(source, h))
    low = {x for x in h if h.degree(x) == 5}
    check(set(dict(h.degree()).values()) == {5, k} and len(low) == 2*seed.size())
    check(short_separators(g, h) == {(5, (5, n-5)): len(low)})
    for x, y in h.edges:
        check(x in low or y in low)
        single(g, h, x, y)
    small = h.subgraph(low)
    check(all(small.degree(i) == 3 and nx.triangles(small, i) == 1 for i in small))
    ends = Counter(alternate_block(h, u, v) for u, v in small.edges)
    check(ends == {(5, k): len(low), (k, k): len(low)//2})
    p = colour(h, low)
    flow = {e["primal"]: p[i] ^ p[j] for i, j, e in h.edges(data=True)}
    for i in g:
        check({flow[edge(i, j)] for j in g[i]} == {1, 2, 3})
    print(n, "vertices,", h.size(), "single-zero flows,", dict(ends),
          "blocked openings, shared colouring", "".join(str(p[i]) for i in sorted(p)))


if __name__ == "__main__":
    replay(nx.octahedral_graph(), 56, 8)
    replay(nx.icosahedral_graph(), 140, 10)
