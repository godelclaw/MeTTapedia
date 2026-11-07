#!/usr/bin/env python3
"""Construct the two-junction, three-cone disks used by the release obstruction.

Three disjoint sixty-degree sectors are removed from an integer triangular
lattice and their boundary rays identified. Boundary gluing is checked by
literal native dart replay in the consumer. The construction uses no colours.
"""
from collections import Counter, defaultdict
import networkx as nx
steps = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]

def det(a, b):
    return a[0] * b[1] - a[1] * b[0]

def construct(lengths=(9, 10, 11), bridge=12, R=30):
    A = (0, 0)
    Z = (bridge, 0)
    rays = [(A, 2, lengths[0]), (Z, 1, lengths[1]), (Z, 5, lengths[2])]
    cones = [((a[0] + l * steps[j][0], a[1] + l * steps[j][1]), j) for (a, j, l) in rays]
    V = {(x, y) for x in range(-R, R + 1) for y in range(-R, R + 1) if max(abs(x), abs(y), abs(x + y)) <= R}
    F = []
    for x in range(-R - 1, R + 1):
        for y in range(-R - 1, R + 1):
            for t in [((x, y), (x + 1, y), (x, y + 1)), ((x + 1, y), (x + 1, y + 1), (x, y + 1))]:
                if not set(t) <= V:
                    continue
                p = tuple((sum((v[i] for v in t)) for i in [0, 1]))
                if any((det((p[0] - 3 * a[0], p[1] - 3 * a[1]), steps[(j + 1) % 6]) > 0 and det(steps[j], (p[0] - 3 * a[0], p[1] - 3 * a[1])) > 0 for (a, j) in cones)):
                    continue
                F.append(t)
    actual = {v for t in F for v in t}
    parent = {v: v for v in actual}

    def root(v):
        while parent[v] != v:
            v = parent[v]
        return v
    for (a, j) in cones:
        k = 1
        while True:
            u = (a[0] + k * steps[j][0], a[1] + k * steps[j][1])
            v = (a[0] + k * steps[(j + 1) % 6][0], a[1] + k * steps[(j + 1) % 6][1])
            if not {u, v} <= actual:
                break
            parent[root(u)] = root(v)
            k += 1
    points = sorted({root(v) for v in actual})
    ids = {v: i for (i, v) in enumerate(points)}
    coord = {v: ids[root(v)] for v in actual}
    fs = [tuple((coord[v] for v in t)) for t in F]
    inc = defaultdict(list)
    for t in fs:
        assert len(set(t)) == 3
        for (a, b) in zip(t, t[1:] + t[:1]):
            inc[tuple(sorted((a, b)))].append((a, b))
    assert all((len(es) <= 2 for es in inc.values()))
    nxt = {es[0][0]: es[0][1] for es in inc.values() if len(es) == 1}
    boundary = []
    v = min(nxt)
    while v not in boundary:
        boundary.append(v)
        v = nxt[v]
    assert v == boundary[0] and len(boundary) == len(nxt)
    G = nx.Graph()
    G.add_edges_from(inc)
    inner = Counter((G.degree(v) for v in set(G) - set(boundary)))
    assert inner[5] == 3 and set(inner) <= {5, 6}, inner
    assert len(G) - G.number_of_edges() + len(fs) == 1
    S = {coord[k, 0] for k in range(bridge + 1)}
    for (a, j, l) in rays + [(A, 4, R)]:
        for k in range(l + 1):
            S.add(coord[a[0] + k * steps[j][0], a[1] + k * steps[j][1]])
    assert nx.is_connected(G.subgraph(S))
    return dict(graph=G, faces=fs, region=S, coords=coord, boundary=boundary, cones=[coord[a] for (a, j) in cones], junctions=[coord[A], coord[Z]])
