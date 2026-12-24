"""Geometric controls for circulation and the alternating rim.

All graphs here are triangulations. Labels are zero based. Keep the
rotation when reading the five and six on each side of a triangle.
The small extension search is used only to check a negative control.
"""
import networkx as nx

from augment import check, edge, geometry, short_separators
from four_port import ORBIT, RETURN, SPARE, SQUARE
from site_orbit import dual


def sphere(g):
    plane, emb = nx.check_planarity(g)
    check(plane and g.size() == 3*len(g)-6 and min(dict(g.degree()).values()) >= 5)
    emb.check_structure()
    faces = dual([sorted(y for y in g[x] if y > x) for x in range(len(g))])
    check(set(short_separators(faces, geometry(faces))) == {(5, (5, len(faces)-5))})
    return {i: list(emb.neighbors_cw_order(i)) for i in g}


def remaining(g, adj):
    # Allow all centres. Start with all fives. First take the closure
    # of the reversible passages, then delete until a fixed point.
    fives = {x for x in g if len(adj[x]) == 5}
    walk = nx.Graph(g.subgraph(fives))
    offers = []
    for h, row in adj.items():
        for i in range(len(row)):
            r = row[i:] + row[:i]
            if len(r) == 7 and set(r[:3]) <= fives:
                offers.append((r[1], r[4], r[5]))
            if len(r) != 6 or not set(r[:2]) <= fives:
                continue
            if set(r[3:5]) <= fives:
                walk.add_edge(r[0], r[3])
            for x, v in [(r[1], r[2]), (r[0], r[5])]:
                t = adj[v]
                if len(t) == 6:
                    j, k = t.index(x), t.index(h)
                    check((j-k) % 6 in (1, 5))
                    offers.append((x, t[(j+3) % 6], t[(k+3) % 6]))
    parts = list(nx.connected_components(walk))
    current = fives
    while current:
        sources = {i for i, a, b in offers if a in current and b in current}
        keep = {x for group in parts if sources & group for x in group} & current
        if keep == current:
            break
        current = keep
    return current


def build(k):
    # Sector i has consecutive labels y, x, h, v, c, d, w.
    check(k >= 4)
    g = nx.Graph()
    pole = 7*k

    def star(z, row):
        for a, b in zip(row, row[1:] + row[:1]):
            g.add_edges_from([(z, a), (a, b)])

    for i in range(k):
        y, x, h, v, c, d, w = range(7*i, 7*i+7)
        nxt = 7*((i+1) % k)
        star(h, [y, x, v, c, d, w])
        star(v, [h, x, pole, nxt+1, nxt, c])
        g.add_edge(c, nxt+6)
    outer = [7*i+j for i in range(k) for j in (6, 5, 4)]
    for i, z in enumerate(outer):
        a = pole+1+i
        b = pole+1+(i+1) % len(outer)
        g.add_edges_from([(z, a), (z, b), (a, b), (a, 10*k+1)])
    return g


def extends(g, c):
    if len(c) == len(g):
        return True
    choices = {u: set(range(4)) - {c[v] for v in g[u] if v in c}
               for u in g if u not in c}
    u = min(choices, key=lambda x: (len(choices[x]), -len(g[x]), x))
    return any(extends(g, {**c, u: t}) for t in choices[u])


def witness(k, before, after, diff, expected):
    g = build(k)
    adj = sphere(g)
    pole = 7*k
    rim = adj[pole]
    if rim[(rim.index(1)+1) % len(rim)] != 3:
        rim = rim[::-1]
    check(len(rim) == 2*k)
    active = set(rim)
    for x, v in zip(rim, rim[1:]+rim[:1]):
        tip, = set(adj[x]) & set(adj[v]) - {pole}
        check((len(adj[x]), len(adj[v]), len(adj[tip])) in [(5, 6, 6), (6, 5, 5)])
        active.add(tip)
    check(active == {7*i+j for i in range(k) for j in range(4)})
    check(remaining(g, adj) == {7*i+j for i in range(k) for j in range(2)})
    # The five is 1, the rim six is 3, the outer six is 2.
    check(adj[2][(adj[2].index(1)+3) % 6] == 5)
    p, q = list(map(int, before)), list(map(int, after))
    check(len(p) == len(q) == len(g) and set(p+q) == set(range(4)))
    check({edge(i, j) for i, j in g.edges() if p[i] == p[j]} == {(2, 5)})
    check(all(q[i] != q[j] for i, j in g.edges()))
    outside = g.subgraph(set(g) - active)
    check(not extends(g, {i: p[i] for i in outside if i != pole}))
    pairs = nx.Graph()
    pairs.add_nodes_from(outside)
    pairs.add_edges_from((i, j) for i, j in outside.edges() if p[i] ^ p[j] == diff)
    changed = {i for i in outside if p[i] != q[i]}
    check(changed == expected == nx.node_connected_component(pairs, min(changed)))
    check(all(p[i] ^ q[i] == diff for i in changed))
    print(len(g), "vertices, changed exterior component", sorted(changed))
    return g


def main():
    g = witness(4, '130230303203011230102321020211212321323130',
                '021030313203101230102321320211212321323130', 1, {12, 13})
    witness(5, '1302103032010323023131032102031020310230232020320231',
            '1320103230212303203131230102231020310232032020320231', 2, {12, 39, 40})
    check(set(g[4]) & set(g[2]) == {3, 5} and not g.has_edge(3, 5))
    g.remove_edge(4, 2)
    g.add_edge(3, 5)
    check(not remaining(g, sphere(g)))
    print("single diagonal flip, no closed set of these offers")
    for title, rows, size in [('SPARE', SPARE, 9), ('RETURN', RETURN, 15),
                              ('SQUARE', SQUARE, 0), ('ORBIT', ORBIT, 0)]:
        g = nx.Graph((i, j) for i, row in enumerate(rows) for j in row)
        left = remaining(g, sphere(g))
        check(len(left) == size)
        print(title, "returning fives", sorted(left))


if __name__ == '__main__':
    main()
