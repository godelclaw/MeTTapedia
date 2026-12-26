"""A common boundary circuit can coexist with a remote odd circuit.

The examples use the actual exterior graph. A successful instance
reconstructs all three edge colours on the cubic sphere.
"""

from collections import Counter
from itertools import combinations, pairwise

import networkx as nx

from augment import check, edge, geometry, perfect, remainder, short_separators
from four_port import dual
from phase_nine_choice import ready
from phase_splice import HEX, ROWS


def extend(g, w, ports, tips, keep, exterior):
    m = exterior | {edge(a, b) for i, (a, b) in enumerate(zip(ports, tips)) if i not in keep}
    if len(w) == 8 and keep == {2, 3}:
        m |= {edge(w[3], w[4]), edge(w[7], w[0])}
    else:
        if len(w) == 8:
            m.add(edge(w[0], w[4]))
        if keep:
            m.add(edge(*(ports[i] for i in keep)))
    check(nx.is_perfect_matching(g, m))
    z = remainder(g, m)
    check(nx.is_connected(z.subgraph(w)) and all(len(z[i]) == 2 for i in z))
    remote = tuple(sorted(len(c) for c in nx.connected_components(z) if c.isdisjoint(w)
                          and len(c) % 2))
    check(ready(g, m) == (not remote))
    if not remote:
        paint = dict.fromkeys(m, 2)
        for part in nx.connected_components(z):
            cycle = nx.find_cycle(z, source=min(part))
            check(len(cycle) == len(part) and len(cycle) % 2 == 0)
            for i, (x, y) in enumerate(cycle):
                paint[edge(x, y)] = i % 2
        check(all({paint[edge(i, j)] for j in g[i]} == {0, 1, 2} for i in g))
    return remote


def boundary(g, w):
    check(len(set(w)) == len(w) and len(w) in (6, 8))
    rim = {edge(i, j) for i, j in pairwise(w + w[:1])}
    ports = w
    if len(w) == 8:
        rim.add(edge(w[0], w[4]))
        ports = tuple(w[i] for i in (1, 2, 3, 7, 6, 5))
    check({edge(i, j) for i, j in g.subgraph(w).edges} == rim)
    tips = [next(j for j in g[i] if j not in w) for i in ports]
    check(len(set(tips)) == 6)
    rest = set(g) - set(w) - set(tips)
    result = {}
    for k in range(6):
        keep = {k-1, k} if k else set()
        left = rest | {tips[i] for i in keep}
        result[k] = Counter(extend(g, w, ports, tips, keep, m) for m in perfect(g, left))
    check(any(result.values()))
    return result


def two_faces():
    g = nx.dodecahedral_graph()
    d = geometry(g)
    check(short_separators(g, d) == {(5, (5, 15)): 12})
    check(all(len(d[i]) == 5 for i in d))
    emb = nx.check_planarity(g)[1]
    x, y = 0, 1
    w = tuple(emb.traverse_face(x, y)[1:] + emb.traverse_face(y, x)[1:])
    outside = list(perfect(g, set(g) - set(w)))
    check(len(outside) == 4 and all(m & n for m, n in combinations(outside, 2)))
    result = boundary(g, w)
    check(all(result[i][()] for i in range(1, 6)))
    print("Two pentagons, no disjoint exterior pair, remote odd lengths", result)


def hexagon():
    g = dual(ROWS)
    d = geometry(g)
    check(short_separators(g, d) == {(5, (5, 25)): 12})
    emb = nx.check_planarity(g)[1]
    check(any(set(emb.traverse_face(*uv)) == set(HEX) for uv in (HEX[:2], HEX[1::-1])))
    result = boundary(g, HEX)
    check(result[1][()] and result[2] and not result[2][()])
    print("Hexagon, remote odd lengths for each choice", result)


if __name__ == "__main__":
    two_faces()
    hexagon()
