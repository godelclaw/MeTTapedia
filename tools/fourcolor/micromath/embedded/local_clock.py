"""A twenty-step pentagon orbit with a short, compatible escape.

The seed triangulation came from plantri (Brinkmann and McKay). Diagonal
flips at intermediate colourings produced the example below. The replay
uses only the final graph and initial colours. Vertex 21 is the hole.
The digits encode 2 * current + previous, as in LocalClockTape.
"""
from collections import deque
from itertools import combinations, pairwise

import networkx as nx

from augment import check, geometry, short_separators

UPPER = ((1, 2, 3, 4, 5), (2, 5, 6, 8, 10), (3, 10, 11, 12),
         (4, 12, 13, 14), (5, 14, 15), (6, 15, 16), (7, 8, 16),
         (8, 16, 17, 18, 24), (9, 10, 18), (10, 18, 19, 20),
         (11, 20), (12, 20, 21), (13, 21), (14, 21, 22), (15, 22, 23),
         (16, 23, 24), (24,), (18, 24, 25, 26), (19, 25), (20, 25, 27),
         (21, 22, 23, 27), (22,), (23,), (24, 26, 27), (26,), (26, 27),
         (27,), ())
HOLE = 21
INITIAL = '201013201020323212313-103012'


def disk(upper=UPPER, hole=HOLE):
    graph = nx.Graph((i, j) for i, row in enumerate(upper) for j in row)
    n = len(upper)
    check(len(graph) == n and graph.size() == 3*n-6)
    ok, emb = nx.check_planarity(graph)
    check(ok)
    emb.check_structure()
    faces, seen = {}, set()
    for x, y in emb.edges():
        if (x, y) not in seen:
            t = tuple(emb.traverse_face(x, y, seen))
            check(len(t) == 3)
            for u, v in pairwise(t + t[:1]):
                faces[u, v] = t
    g = nx.convert_node_labels_to_integers(nx.Graph(
        (faces[i, j], faces[j, i]) for i, j in graph.edges()))
    check(len(g) == 2*n-4)
    check(set(short_separators(g, geometry(g))) == {(5, (5, 2*n-9))})
    outer = tuple(emb.neighbors_cw_order(hole))
    check(len(outer) == 5)
    graph.remove_node(hole)
    return graph, outer


def proper(g, d):
    return set(d) == set(g) and all(0 <= c < 4 for c in d.values()) and all(
        d[u] != d[v] for u, v in g.edges())


def rim(o, d):
    return tuple(d[i] for i in o)


def tick(g, o, d):
    check(proper(g, d) and rim(o, d) == (0, 3, 2, 1, 3))
    zero = {i for i in g if d[i] < 2}
    check(nx.has_path(g.subgraph(zero), o[0], o[3]))
    component = nx.node_connected_component(g.subgraph(set(g)-zero), o[4])
    check(component.intersection(o) == {o[4]})
    t = {i: (2, 0, 1, 3)[c] if i in component else (2, 0, 3, 1)[c]
         for i, c in d.items()}
    new = o[3:] + o[:3]
    check(proper(g, t) and rim(new, t) == (0, 3, 2, 1, 3))
    return new, t, component


def canonical(g, d):
    names = {}
    return tuple(names.setdefault(d[i], len(names)) for i in sorted(g))


def swaps(g, d):
    for a, b in combinations(range(4), 2):
        part = {i for i in g if d[i] in (a, b)}
        for comp in sorted(nx.connected_components(g.subgraph(part)), key=min):
            t = {u: a+b-c if u in comp else c for u, c in d.items()}
            check(proper(g, t))
            yield t, (a, b, tuple(sorted(comp)))


def unlock(g, o, d, hole=HOLE):
    """Shortest Kempe route modulo a permutation of all four colours."""
    queue = deque([(d, [])])
    seen = {canonical(g, d)}
    while queue:
        z, path = queue.popleft()
        if len(set(rim(o, z))) < 4:
            z[hole] = min(set(range(4))-set(rim(o, z)))
            full = g.copy()
            full.add_edges_from((hole, i) for i in o)
            check(proper(full, z))
            return path, ''.join(str(z[i]) for i in range(len(full)))
        for u, move in swaps(g, z):
            key = canonical(g, u)
            if key not in seen:
                queue.append((u, path+[move]))
                seen.add(key)
    raise RuntimeError('No exit from this class')


def main():
    g, rim_order = disk()
    start = {i: int(c) for i, c in enumerate(INITIAL) if c != '-'}
    o, = (r[j:] + r[:j] for r in (rim_order, rim_order[::-1]) for j in range(5)
          if rim(r[j:] + r[:j], start) == (0, 3, 2, 1, 3))
    first = o
    d = start
    seen, sizes = set(), []
    for _ in range(20):
        key = canonical(g, d)
        check(key not in seen)
        seen.add(key)
        o, d, region = tick(g, o, d)
        sizes.append(len(region))
    check(o == first and d == start)
    print('twenty actual short-component switches', sizes)
    route, full = unlock(g, o, d)
    check(len(route) == 2)
    print('shortest free Kempe path', route)
    print('complete colouring', full)


if __name__ == '__main__':
    main()
