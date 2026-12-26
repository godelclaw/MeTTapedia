"""Prescribed two-colour assignments and simultaneous triangle choices.

Start with pentagonal triangles from a bipyramid. Split one or both
poles and repair each side of a split by a new pentagon. This creates
contacts between large faces. The first example also has a different,
proper assignment on the large faces with no extension.
"""

from collections import Counter
from itertools import combinations

import networkx as nx

from augment import check, geometry, short_separators
from phase_barriers import single
from phase_low_spheres import extend
from site_orbit import dual


def split(h, base, u, arc):
    """Peel off the two triangles incident to the middle spoke of the arc."""
    start, middle, end = arc
    w = len(h)
    h.add_edge(u, w)
    for x in list(h[u]):
        if x == w:
            continue
        side, = (set(h[x]) & set(base)) - {u}
        if side == middle or (side in (start, end) and
                              any(h.has_edge(j, middle) for j in h[x] if j >= len(base))):
            h.remove_edge(u, x)
            h.add_edge(w, x)
    for v in (start, end):
        a, = set(h[u]) & set(h[v])
        b, = set(h[w]) & set(h[v])
        h.remove_edge(a, b)
        i = len(h)
        h.add_edges_from((i, y) for y in (a, b, u, w, v))
    return w


def build(n, arcs):
    base = nx.cycle_graph(n)
    base.add_edges_from((i, j) for j in (n, n+1) for i in range(n))
    h = extend(base)
    centres = {split(h, base, n+i, arc) for i, arc in enumerate(arcs)}
    return h, centres


def verify(h):
    rows = tuple(tuple(j for j in sorted(h[i]) if j > i) for i in h)
    g = dual(rows)
    d = geometry(g)
    check(nx.is_isomorphic(d, h))
    low = {x for x in h if len(h[x]) == 5}
    check(min(map(len, h.adj.values())) == 5)
    check(short_separators(g, d) == {(5, (5, len(g)-5)): len(low)})
    for x, y in d.edges:
        single(g, d, x, y)
    small = h.subgraph(low)
    check(max(dict(small.degree()).values()) <= 3)
    triangles = [tuple(sorted(c)) for c in nx.enumerate_all_cliques(small) if len(c) == 3]
    check(len(set().union(*triangles)) == 3*len(triangles))
    print(len(g), "vertices,", g.size(), "single-zero flows,", len(triangles), "triangles")
    return low, triangles


def allowed(h, low, triangles, dark):
    light = set(h) - low - dark
    check(dark <= set(h) - low)
    check(nx.is_empty(h.subgraph(dark)) and nx.is_empty(h.subgraph(light)))
    return [{x for x in t if not (set(h[x]) & dark and set(h[x]) & light)}
            for t in triangles]


def spacing(h, low, triangles, dark):
    hot = set().union(*(set(h[i]) for i in dark)) & low
    marked = [set(t) - hot for t in triangles if set(t) & hot]
    check(all(len(t) == 1 for t in marked))
    tips = set().union(*marked)
    outside = h.subgraph(low - hot)
    for i, j in combinations(tips, 2):
        check(j not in nx.single_source_shortest_path_length(outside, i, cutoff=3))
    keep = [{x for x in set(t) - hot if not set(h[x]) & tips} for t in triangles]
    check(all(keep))
    for k, s in enumerate(keep):
        for x in s:
            check(all(any(not h.has_edge(x, y) for y in t)
                      for j, t in enumerate(keep) if j != k))
    return keep


def select(h, low, tiles, keep):
    graph = nx.Graph()
    for i, row in enumerate(keep):
        for x in sorted(row):
            slot = frozenset({x} | ((set(h[x]) & low) - set(tiles[i])))
            check(len(slot) <= 2)
            graph.add_edge(i, slot, corner=x)
    matches = nx.bipartite.maximum_matching(graph, top_nodes=range(len(tiles)))
    picks = {graph[i][matches[i]]["corner"] for i in range(len(tiles))}
    check(len(picks) == len(tiles) and nx.is_empty(h.subgraph(picks)))
    return picks


def complete(h, low, tiles, dark):
    options = allowed(h, low, tiles, dark)
    keep = spacing(h, low, tiles, dark)
    check(all(s <= t for s, t in zip(keep, options, strict=True)))
    picks = select(h, low, tiles, keep)
    p = {i: int(i in dark or i in picks) for i in set(h) - low | picks}
    check(all(p[i] != p[j] for i, j in h.subgraph(p).edges))
    left = h.subgraph(low - picks)
    for x, y in left.edges:
        u, v = set(h[x]) & set(h[y])
        left[x][y]["bit"] = p[u] ^ p[v]
    for x in left:
        check(len({left[x][y]["bit"] for y in left[x]}) == len(left[x]))
    p.update({i: 2 + bit for i, bit in nx.bipartite.color(left).items()})
    check(all(p[x] != p[y] for x, y in h.edges))
    for t in nx.enumerate_all_cliques(h):
        if len(t) == 3:
            check({p[x] ^ p[y] for x, y in combinations(t, 2)} == {1, 2, 3})
    print("centres", sorted(dark), "available", dict(Counter(map(len, keep))),
          "shared colouring", "".join(str(p[i]) for i in sorted(h)))


def fail(h, low, tiles, dark):
    options = allowed(h, low, tiles, dark)
    for i, j in combinations(range(len(tiles)), 2):
        if len(options[i]) == len(options[j]) == 1:
            x, = options[i]
            y, = options[j]
            if h.has_edge(x, y):
                shared = (set(h[x]) & set(h[y])) - low
                check(shared)
                print("failed prescription", sorted(dark), "forces",
                      tiles[i], x, "and", tiles[j], y, "beside", sorted(shared))
                return
    raise AssertionError("expected adjacent forced corners")


if __name__ == "__main__":
    h, dark = build(4, [(0, 1, 2)])
    low, tiles = verify(h)
    complete(h, low, tiles, dark)
    fail(h, low, tiles, {4, 5})
    h, dark = build(8, [(0, 1, 2), (4, 5, 6)])
    complete(h, *verify(h), dark)
