"""An opening trapped on both sides and an escape with a punctured disk.

The constructions preserve the old graph on its original vertices.
A switch on the larger graph restricts to a union of whole switches.
No search over the added pieces is needed for the negative result.
"""
from collections import deque

import networkx as nx

from four_port import Opening, RETURN, TRAPPED, check, dual, geometry, inputs
from port_dual import Dual


def steps(g, p):
    for a in range(1, 4):
        h = nx.Graph()
        h.add_nodes_from(g)
        h.add_edges_from((x, y) for x, y in g.edges if p[x] ^ p[y] == a)
        for part in nx.connected_components(h):
            yield a, min(part), bytes(t ^ a if i in part else t for i, t in enumerate(p))


def lock(g, p, u, v):
    seen, todo = {p}, deque([p])
    while todo:
        t = todo.popleft()
        check(t[u] == t[v] and all(t[i] != t[j] for i, j in g.edges))
        for _, _, q in steps(g, t):
            if q not in seen:
                seen.add(q)
                todo.append(q)
    check(len(seen) == 144)
    print("locked class on the original exterior", len(seen))


def join(g, p, triangle):
    # Glue a coloured icosahedron along 0,1,5. The three boundary
    # colours specify the entire palette permutation.
    i = nx.icosahedral_graph()
    row = bytes(map(int, "012312013023"))
    check(all(row[x] != row[y] for x, y in i.edges))
    boundary = (0, 1, 5)
    vertices = dict(zip(boundary, triangle, strict=True))
    palette = {row[x]: p[vertices[x]] for x in boundary}
    check(len(set(palette.values())) == 3)
    a, = set(range(4)) - set(palette)
    b, = set(range(4)) - set(palette.values())
    palette[a] = b
    for x in sorted(set(i) - set(boundary)):
        vertices[x] = len(p)
        p.append(palette[row[x]])
    g.add_edges_from((vertices[x], vertices[y]) for x, y in i.edges)


def add(g, p, u, v):
    path = g.subgraph(set(g[u]) - {v})
    tips = sorted(x for x in path if path.degree(x) == 1)
    a, b, c, d = nx.shortest_path(path, *tips)
    check(len(path) == 4 and path.size() == 3)
    row = [v, a]
    for x, y in ((a, b), (c, d)):
        t = len(p)
        p.append(p[u] ^ p[x] ^ p[y])
        g.add_edges_from((t, i) for i in (u, x, y))
        join(g, p, (t, x, y))
        row.extend([t, y])
        if y == b:
            row.append(c)
    return row


def verify(g, emb, row, u):
    check(len(row) == 7 and set(row) == set(g[u]))
    order = list(emb.neighbors_cw_order(u))
    i = order.index(row[0])
    cycle = order[i:] + order[:i]
    check(row == cycle or row == cycle[:1] + cycle[:0:-1])
    for x, y, z in (row[1:4], row[4:]):
        check(g.has_edge(x, y) and g.has_edge(y, z) and g.has_edge(x, z))


def swap(g, p, a, r):
    check(a in (1, 2, 3))
    h = g.subgraph([i for i in g if p[i] in (p[r], p[r] ^ a)])
    part = nx.node_connected_component(h, r)
    for i in part:
        p[i] ^= a
    check(all(p[i] != p[j] for i, j in g.edges))
    return len(part)


def handoff(g, start, row, u, i, pre, tail):
    # The first switch prepares one of the rigid patterns. Only the
    # centre and a single further rim position change on the boundary.
    p = bytearray(start)
    outside = g.copy()
    outside.remove_edge(u, row[0])
    swap(outside, p, pre, 0)
    check(p[u] == p[row[0]])
    palette = list(dict.fromkeys(p[x] for x in row))
    word = "".join(str(palette.index(p[x])) for x in row)
    check(word == ("0123213" if i == 1 else "0123132"))
    a = p[u] ^ p[row[i]]
    before = bytes(p)
    outside.remove_edge(u, row[i])
    check(swap(outside, p, a, u) == 7)
    outside.add_edge(u, row[0])
    check(all(p[j] != p[k] for j, k in outside.edges) and p[u] == p[row[i]])
    check([k for k in range(7) if p[row[k]] != before[row[k]]] == [5 if i == 1 else 2])
    for j, k in g.edges:
        check(((before[j] ^ before[k]) in (0, a)) == ((p[j] ^ p[k]) in (0, a)))
    for difference, root in tail:
        swap(outside, p, difference, root)
    check(all(p[j] != p[k] for j, k in g.edges))
    print("handoff at", u, "to", row[i], "then complete in", len(tail), "vertex switches")


def main():
    source = dual(RETURN)
    op = Opening(source, (1, 3))
    d = Dual(op)
    u, v = d.u, d.v
    start = d.lift(op.start(*inputs(source, TRAPPED)))
    lock(d.g, start, u, v)
    small = geometry(source)
    g, p = small.copy(), bytearray(start)
    a, b = add(g, p, u, v), add(g, p, v, u)
    plane, emb = nx.check_planarity(g)
    check(plane and len(g) == len(p) == 68 and g.size() == 3*len(g)-6)
    emb.check_structure()
    verify(g, emb, a, u)
    verify(g, emb, b, v)
    check(bytes(p[:len(start)]) == start and all(g.has_edge(*e) for e in d.g.edges))
    check(min(dict(g.degree).values()) == 5)
    check({frozenset((i, j)) for i, j in g.edges if p[i] == p[j]} == {frozenset((u, v))})
    # The two common neighbours have the same colour, giving uniform ports.
    check(p[a[1]] == p[a[6]] and set(g[u]) & set(g[v]) == {a[1], a[6]})
    cubic = dual(tuple(tuple(j for j in g[i] if j > i) for i in range(len(g))))
    check(nx.is_isomorphic(geometry(cubic), g))
    check(all(not (set(cubic[i]) & set(cubic[j])) for i, j in cubic.edges))
    check(all(len(set(cubic[i]) & set(cubic[j])) <= 1 for i in cubic for j in cubic if i < j))
    print("two confined heptagons", a, b, "on", len(g), "vertices,", len(cubic), "dual vertices")

    # Each repair starts afresh. The two sides and both directions
    # use a swap on seven vertices and preserve the chosen support.
    handoff(g, p, a, u, 1, 2, [(3, 2), (2, 0), (3, 0)])
    handoff(g, p, a, u, 6, 1, [(1, 2), (3, 0), (1, 1), (2, 1)])
    handoff(g, p, b, v, 1, 1, [(1, 1), (2, 1), (3, 1), (1, 1), (2, 0)])
    handoff(g, p, b, v, 6, 2, [(1, 0), (3, 0)])

    # Open only u. Every step uses the full component in the enlarged disk.
    disk = g.copy()
    disk.remove_node(u)
    route, colour = [(1, 0), (2, 0), (1, 2), (3, 3)], 1
    sizes = [swap(disk, p, x, i) for x, i in route]
    for i, j, k in (a[1:4], a[4:]):
        if p[j] == colour:
            sizes.append(swap(disk, p, p[i] ^ p[k], j))
    p[u] = colour
    check(all(p[i] != p[j] for i, j in g.edges))
    check(sizes == [13, 25, 24, 9, 6])
    print("repaired from the same start, component sizes", sizes)


if __name__ == "__main__":
    main()
