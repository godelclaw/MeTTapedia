"""Recover a marking, colour the whole sphere, and check the cost of a successful sign field."""

from collections import defaultdict, deque
from itertools import combinations

import networkx as nx

from augment import check, edge, geometry, short_separators
from local_crown import CUT, INITIAL, source


def tags(g, c):
    root = min(g)
    p = {root: 0}
    for i, j in nx.bfs_edges(g, root):
        p[j] = p[i] ^ int(edge(i, j) not in c)
    check(len(p) == len(g))
    check({edge(i, j) for i, j in g.edges() if p[i] == p[j]} == c)
    return p


def palette(net):
    """Peel matchings. A vertex at maximum degree cannot take a diagonal."""
    check(nx.is_bipartite(net))
    h = net.copy()
    part = nx.bipartite.color(h)
    table = {}
    for colour in (3, 2, 1):
        double = nx.Graph()
        for v in h:
            double.add_nodes_from([(0, v), (1, v)])
            check(h.degree(v) <= colour)
            if h.degree(v) < colour:
                double.add_edge((0, v), (1, v))
            for w in h[v]:
                double.add_edge((0, v), (1, w))
        hit = nx.bipartite.maximum_matching(double, top_nodes={(0, v) for v in h})
        check(len(hit) == len(double))
        for v in h:
            w = hit[0, v][1]
            if part[v] == 0 and v != w:
                h.remove_edge(v, w)
                table[v, w] = table[w, v] = colour
    check(h.size() == 0)
    check(all(len({table[i, j] for j in net[i]}) == net.degree(i) for i in net))
    return table


def refine(g, c):
    """Subdivide the old triangles and open the marked midpoints."""
    dual = geometry(g)
    corners = defaultdict(set)
    split = nx.Graph()
    name = {}
    for x, y, (i, j) in dual.edges(data="primal"):
        e = edge(i, j)
        corners[i].update((x, y))
        corners[j].update((x, y))
        if e in c:
            split.add_edges_from([(i, e), (j, e)])
        else:
            split.add_edge(i, j)
        name[i, j] = name[j, i] = edge(x, y)
    table = palette(split)
    points, triangles, seams = {}, [], set()
    paint = {}

    def point(label, ink):
        v = points.setdefault(label, len(points))
        check(paint.setdefault(v, ink) == ink)
        return v

    for i in sorted(g):
        row = {}
        for j in g[i]:
            e = edge(i, j)
            row[name[i, j]] = point((i if e in c else None, e), table[i, e if e in c else j])
        check(set(row) == {edge(x, y) for x, y in combinations(corners[i], 2)})
        triangles.append(tuple(row.values()))
        for x in sorted(corners[i]):
            triangles.append((point(x, 0), *(m for pair, m in row.items() if x in pair)))
    for i, j in sorted(c):
        k = len(triangles)
        seams.add((k, k+1))
        for x in name[i, j]:
            triangles.append((points[x], points[i, (i, j)], points[j, (i, j)]))

    sides = defaultdict(list)
    for k, triple in enumerate(triangles):
        check(len({paint[v] for v in triple}) == 3)
        for u, v in combinations(triple, 2):
            sides[edge(u, v)].append(k)
    fresh, actual = nx.Graph(), nx.Graph()
    for (x, y), (i, j) in sides.items():
        fresh.add_edge(i, j, ink=paint[x] ^ paint[y])
        actual.add_edge(x, y, primal=edge(i, j))
    check(all(set(fresh[i][j]["ink"] for j in fresh[i]) == {1, 2, 3} for i in fresh))
    check(len(actual) == len(paint) and len(fresh) == len(triangles))
    check(len(fresh) == 4*len(g) + 2*len(c))
    return fresh, seams, actual, {points[i] for i in dual}


def recover(d):
    """No construction labels are read here."""
    plane, emb = nx.check_planarity(d)
    check(plane)
    emb.check_structure()
    stars = {i: list(emb.neighbors_cw_order(i)) for i in d}
    pairs = {edge(i, j) for i, j in d.edges() if d.degree(i) == d.degree(j) == 5}
    seeds = set()
    for x, y in pairs:
        row = stars[x]
        k = row.index(y)
        seeds.update((row[k-1], row[(k+1) % 5]))
    old = set(seeds)
    queue = deque(sorted(old))
    while queue:
        v = queue.popleft()
        for u in d[v]:
            row = stars[u]
            if len(row) == 6:
                w = row[(row.index(v)+3) % 6]
                if w not in old:
                    old.add(w)
                    queue.append(w)
    return old, seeds, stars, pairs


def aligned(old, seeds, stars):
    if not seeds or not seeds <= old:
        return False
    for i, row in stars.items():
        marks = set(row) & old
        if i in old:
            if len(row) % 2 or marks:
                return False
        elif len(marks) != 2 or len(row) not in (5, 6):
            return False
        else:
            a, b = (row.index(x) for x in marks)
            if min(abs(a-b), len(row)-abs(a-b)) != len(row)//2:
                return False
            if len(row) == 5 and not marks <= seeds:
                return False
    return True


def independent_fill(g, d, old):
    """Compute the two partitions again from the recovered set."""
    gaps = {ij for x, y, ij in d.edges(data="primal") if not {x, y} & old}
    sign = tags(g, gaps)
    layers = [nx.Graph(), nx.Graph()]
    for layer in layers:
        layer.add_nodes_from(set(d)-old)
    for x, y, (i, j) in d.edges(data="primal"):
        if (i, j) in gaps:
            check(sign[i] == sign[j])
            layers[sign[i]].add_edge(x, y)
    owner = {}
    for i, layer in enumerate(layers):
        for part in nx.connected_components(layer):
            check(len(part) <= 3)
            check(all(layer.has_edge(x, y) for x, y in combinations(part, 2)))
            for x in part:
                owner[i, x] = (i, min(part))
    net = nx.Graph()
    for x in set(d)-old:
        net.add_edge(owner[0, x], owner[1, x])
    check(net.size() == len(d)-len(old))
    f = palette(net)
    q = {x: 0 if x in old else f[owner[0, x], owner[1, x]] for x in d}
    check(all(q[x] != q[y] for x, y in d.edges()))
    return {ij: q[x] ^ q[y] for x, y, ij in d.edges(data="primal")}


def inputs():
    g = source()
    g.add_edges_from(CUT)
    yield "crown", g, INITIAL
    yield "dodecahedron", nx.dodecahedral_graph(), {
        (0, 1), (2, 6), (5, 15), (9, 13), (12, 16), (18, 19)}


def verify(g, c, d, old, pairs):
    check(len(c) == len(pairs) == 6 and len(set().union(*pairs)) == 12)
    check({d[i][j]["primal"] for i, j in pairs} == c)
    check(short_separators(g, d) == {(5, (5, len(g)-5)): 12})
    sep = min(nx.multi_source_dijkstra_path_length(d, e)[x]
              for e in pairs for f in pairs-{e} for x in f)
    p = tags(g, c)
    total = sum(p[i] for i, j in c)
    f = independent_fill(g, d, old)
    check(all({f[edge(i, j)] for j in g[i]} == {1, 2, 3} for i in g))
    radius = (sep-1)//2
    for tint in (1, 2, 3):
        m = {e for e in f if f[e] == tint}
        check(nx.is_perfect_matching(g, m))
        cycle = g.copy()
        cycle.remove_edges_from(m)
        q = nx.bipartite.color(cycle)
        mandatory = {edge(i, j) for i, j in g.edges() if q[i] == q[j]}
        check(mandatory <= m)
        check(len(mandatory) >= 6 + 2*radius*len(c-m))
        if total in (0, 6):
            check(len(m & c) == 2)
    return sep, (6+8*radius if total in (0, 6) else None)


def replay():
    for label, g, c in inputs():
        check(not aligned(*recover(geometry(g))[:3]))
        for _ in range(2):
            g, c, chart, original = refine(g, c)
            check(recover(chart)[0] == original)
            # Forget the identifiers and read an embedding afresh.
            d = geometry(g)
            old, seeds, stars, pairs = recover(d)
            check(aligned(old, seeds, stars))
            check(len(old) == len(original))
            check(not aligned(old-{min(old)}, seeds, stars))
            sep, bound = verify(g, c, d, old, pairs)
            print(label, len(g), "vertices,", len(old), "old faces, distance", sep,
                  "one-sided lower bound", bound)


if __name__ == "__main__":
    replay()
