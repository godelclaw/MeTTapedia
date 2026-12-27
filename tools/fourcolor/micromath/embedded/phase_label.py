"""Recover a coarse graph and lift its colouring through blank triangles and seams."""

from itertools import combinations

import networkx as nx

from augment import check, edge
from phase_island import cubic, triangles
from phase_jump_cover import recognize


def capped(n):
    base = nx.Graph()
    for i in range(n):
        j = (i+1) % n
        base.add_edges_from([(2*n, i), (2*n+1, n+i), (i, j), (n+i, n+j),
                             (i, n+i), (j, n+i)])
    return base


def flex(n, steps):
    base = capped(n)
    d = nx.Graph()
    mid = {edge(i, j): len(base)+k for k, (i, j) in enumerate(base.edges())}
    for (i, j), x in mid.items():
        d.add_edges_from([(i, x), (x, j)])
        for k in set(base[i]) & set(base[j]):
            d.add_edges_from([(x, mid[edge(i, k)]), (x, mid[edge(j, k)])])
    for i in range(steps):
        j = (i+1) % n
        d.remove_edge(mid[edge(i, j)], mid[edge(i, 2*n)])
        d.add_edge(i, mid[edge(j, 2*n)])
    return nx.convert_node_labels_to_integers(cubic(d))


def marks(d, z):
    level = nx.single_source_shortest_path_length(d, z)

    def parents(v):
        return {i for i in d[v] if level[i] == level[v]-1}

    lower = {i for i in d if level[i] == 2 and len(parents(i)) == 1}
    upper = {j for j in d if level[j] == 4 and
             len(set().union(*(parents(i) & lower for i in parents(j)))) == 2}
    return lower | upper | {z} | {i for i in d if level[i] == 6}


def read(d, a):
    """Check the incidence conditions of Sides.Rim with no ordered labels."""
    if d.subgraph(a).size():
        return
    r = d.subgraph(set(d)-a)
    ts = triangles(r)
    h = set().union(*ts)
    if not h:
        return
    loose = set(r)-h
    pairs = {v: set() for v in h}
    for t in ts:
        cap = set()
        for i, j in combinations(t, 2):
            s = set(d[i]) & set(d[j]) & a
            if len(s) != 1:
                return
            cap.update(s)
            pairs[i].update(s)
            pairs[j].update(s)
        if len(cap) != 3:
            return
    if not all(len(p) == 2 for p in pairs.values()):
        return
    labels = set(map(frozenset, pairs.values()))
    seam = 0
    for i, j in r.subgraph(h).edges():
        if (pairs[i] ^ pairs[j]) not in labels:
            return
        if not (set(r[i]) & set(r[j])):
            seam += 1
    for i in loose:
        tags = {frozenset(pairs[j]) for j in set(r[i]) & h}
        if len(tags) != 1:
            return
        pairs[i] = set(tags.pop())
    for i in loose:
        seen = set()
        for j in set(r[i]) & loose:
            shared = pairs[i] & pairs[j]
            if len(shared) != 1 or seen & shared:
                return
            seen.update(shared)
    coarse = nx.Graph()
    coarse.add_nodes_from(a)
    coarse.add_edges_from(tuple(pair) for pair in labels)
    return r, h, pairs, coarse, len(ts), seam


def recover(d):
    # The poles are unknown. Try all vertices at distance six from some vertex.
    for z in d:
        if nx.eccentricity(d, z) != 6:
            continue
        data = read(d, marks(d, z))
        if data is None:
            continue
        small = data[3]
        n, rem = divmod(len(small)-2, 2)
        if rem or n < 5:
            continue
        base = capped(n)
        if small.size() > base.size():
            continue
        # The last ring may have removed every incidence at one pole.
        # Complete just that wheel before matching the two graphs.
        filled = small.copy()
        holes = list(nx.isolates(small))
        if len(holes) == 1:
            filled.add_edges_from((holes[0], i) for i in small if small.degree(i) == 4)
        match = nx.isomorphism.GraphMatcher(filled, base)
        if match.is_isomorphic():
            check(all(base.has_edge(match.mapping[i], match.mapping[j]) for i, j in small.edges))
            return data, n, match.mapping
    raise ValueError("no recognized marking")


def paint(n):
    colours = {i: i % 2 for i in range(n)}
    colours.update({n+i: 2+i % 2 for i in range(n)})
    if n % 2:
        colours.update({n-1: 2, 2*n-2: 0, 2*n-1: 3})
    colours.update({2*n: 3, 2*n+1: 1})
    check(all(colours[i] != colours[j] for i, j in capped(n).edges()))
    return colours


def extend(r, h, readings):
    # The only nonempty exposed components in these examples are cycles.
    q = {v: readings[v] for v in h}
    low = r.subgraph(set(r)-h)
    for part in nx.connected_components(low):
        cycle = low.subgraph(part)
        check(all(cycle.degree(v) == 2 for v in cycle))
        order, = nx.cycle_basis(cycle)
        bans = [readings[v] for v in order]
        check(all({readings[i] for i in r[v] if i in h} == {readings[v]} for v in order))
        if len(set(bans)) == 1:
            check(len(part) % 2 == 0)
            x, y = sorted({1, 2, 3} - set(bans))
            for i, v in enumerate(order):
                q[v] = (x, y)[i % 2]
        else:
            start = next(i for i, x in enumerate(bans) if x != bans[i-1])
            row = order[start:]+order[:start]
            q[row[0]] = readings[row[-1]]
            for v in row[1:]:
                q[v] = min({1, 2, 3} - {readings[v]} - {q[i] for i in r[v] if i in q})
    return q


def replay(g, counts):
    d, _ = recognize(g)
    (r, h, pairs, small, blanks, seams), n, chart = recover(d)
    check((blanks, seams, len(r)-len(h)) == counts)
    p = paint(n)
    readings = {}
    for i, (x, y) in pairs.items():
        readings[i] = p[chart[x]] ^ p[chart[y]]
        check(readings[i])
    q = extend(r, h, readings)
    q.update(dict.fromkeys(small, 0))
    check(all(q[i] != q[j] for i, j in d.edges))
    w = {e: q[i] ^ q[j] for i, j, e in d.edges(data="primal")}
    check(all({w[edge(i, j)] for j in g[i]} == {1, 2, 3} for i in g))
    print(len(g), "cubic vertices,", len(d), "faces to", len(small), "coarse vertices,",
          len(h), "pins, (triangles, seams, loose)", counts, len(w), "edges checked")


if __name__ == "__main__":
    replay(flex(5, 0), (20, 0, 0))
    replay(flex(7, 1), (27, 2, 0))
    replay(flex(9, 9), (27, 0, 9))
