"""Recognize the opposite-face classes from edges of an unmarked sphere."""

from collections import Counter

import networkx as nx

from augment import check, edge, geometry, short_separators
from phase_mesh import sphere


def truncate(t):
    planar, rot = nx.check_planarity(t)
    check(planar)
    g = nx.Graph()
    for i in t:
        nx.add_cycle(g, [(i, j) for j in rot.neighbors_cw_order(i)])
    g.add_edges_from(((i, j), (j, i)) for i, j in t.edges())
    return g


def belt(r):
    t = nx.Graph()
    for i in range(r):
        j = (i+1) % r
        t.add_edges_from([(2*r, i), (2*r+1, r+i), (i, j), (r+i, r+j),
                          (i, r+i), (j, r+i)])
    return truncate(t)


def open_square():
    # Smooth the two ends of one transversal of a truncated sphere.
    g = sphere(2)[0]
    a, b = (6, 7), (7, 6)
    g.remove_edge(a, b)
    for x in (a, b):
        u, v = g[x]
        g.remove_node(x)
        g.add_edge(u, v)
    return g


def recognize(g):
    d = geometry(g)
    check(min(dict(d.degree()).values()) >= 5)
    check(short_separators(g, d) == {(5, (5, len(g)-5)):
                                     sum(d.degree(x) == 5 for x in d)})
    faces = {v: set() for v in g}
    for x, y, (a, b) in d.edges(data="primal"):
        for i in (a, b):
            faces[i].update((x, y))
    check(all(len(t) == 3 for t in faces.values()))
    jumps = nx.Graph()
    jumps.add_nodes_from(d)
    for x, y, (a, b) in d.edges(data="primal"):
        u, = faces[a] - {x, y}
        v, = faces[b] - {x, y}
        jumps.add_edge(u, v)
    odd = {x for x in d if d.degree(x) % 2}
    check(len(odd) >= 12)
    marks = nx.node_connected_component(jumps, min(odd))
    if len(marks) == len(d):
        return d, None
    check(odd <= marks and all(len(t & marks) == 1 for t in faces.values()))
    rest = d.subgraph(set(d) - marks)
    check(all(d.degree(x) == 2*rest.degree(x) for x in rest))
    check(not any(nx.triangles(rest).values()))
    matching = {p for x, y, p in rest.edges(data="primal")}
    check(nx.is_perfect_matching(g, matching))
    return d, (marks, rest, matching)


def brooks(rest):
    # Precolour two nonadjacent neighbours alike. Leave their common
    # neighbour until last and keep one neighbour in reserve elsewhere.
    for r in rest:
        for x in rest[r]:
            for y in rest[r]:
                if x >= y or rest.has_edge(x, y):
                    continue
                rem = rest.subgraph(set(rest) - {x, y})
                if nx.is_connected(rem):
                    c = {x: 0, y: 0}
                    for v in reversed(list(nx.bfs_tree(rem, r))):
                        c[v] = min({0, 1, 2} - {c[w] for w in rest[v] if w in c})
                    return c
    raise ValueError("no removable pair")


def verify(g, name, expected):
    d, hit = recognize(g)
    if hit is None:
        check(expected is None)
        print(name, len(g), "connected")
        return
    marks, rest, matching = hit
    high = Counter(d.degree(x) for x in rest if d.degree(x) >= 8)
    check(high == expected)
    print(name, len(g), "marked", dict(Counter(d.degree(x) for x in marks)),
          "rest", dict(Counter(d.degree(x) for x in rest)))
    if high:
        return
    colours = brooks(rest)
    check(set(colours.values()) <= {0, 1, 2})
    colours.update(dict.fromkeys(marks, 3))
    w = {p: colours[x] ^ colours[y] for x, y, p in d.edges(data="primal")}
    check(all({w[edge(a, b)] for b in g[a]} == {1, 2, 3} for a in g))
    check(all({p for p in w if w[p] == i} != matching for i in (1, 2, 3)))


if __name__ == "__main__":
    verify(truncate(nx.icosahedral_graph()), "truncated icosahedron", {})
    verify(sphere(2)[0], "mesh", {})
    verify(belt(8), "eight", {})
    verify(open_square(), "square", {8: 1})
    verify(nx.dodecahedral_graph(), "dodecahedron", None)
