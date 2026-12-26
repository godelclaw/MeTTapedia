"""An exchange on a planar disk with one quadrilateral.

Filling the quadrilateral with the missing edge on the pentagon
side destroys the second partition, even allowing new high bits.
"""

import networkx as nx

from phase_layer_turn import align, check, piece, proper


def main():
    x, y, u, w = range(6, 10)
    k = 1
    ring = (y, k, 2, u, 4, 5, w)
    h = nx.cycle_graph(6)
    nx.add_cycle(h, ring)
    h.add_edges_from((x, i) for i in ring)
    h.add_edges_from([(w, 0), (u, 3)])
    check(set(h[k]) == {0, 2, x, y} and set(h[x]) == set(ring))
    full = h.copy()
    nx.add_cycle(full, (0, 1, 2, 3, 10))
    nx.add_cycle(full, (3, 4, 5, 0, 11))
    full.add_edges_from([(10, 1), (10, 2), (11, 4), (11, 5), (10, 11)])
    check(nx.check_planarity(full)[0] and full.number_of_edges() == 3*len(full)-7)

    p = dict(enumerate((0, 3, 2, 1, 2, 3, 0, 1, 3, 2)))
    q = {**p, x: 1, y: 0}
    proper(h, p)
    proper(h, q)
    for r, i, j, l in ((p, 0, 2, 4), (q, 3, 1, 5)):
        check({j, l} <= piece(h, r, i) and r[i] != r[j] == r[l])
    check(set(h[y]) == {x, k, w})
    for i in (0, w, y):
        check(q[i] % 2 == 0)
    filled = full.copy()
    filled.add_edge(0, y)
    check(nx.check_planarity(filled)[0] and nx.triangles(filled, y) > 0)
    check(filled.has_edge(w, 0) and filled.has_edge(w, y))
    check(not nx.is_bipartite(filled.subgraph([0, w, y])))

    for i in (k, u, 5):
        align(h, p, i, k)
    for i in piece(h, p, k):
        p[i] ^= 2
    proper(h, p)
    for i in (2, 4):
        align(h, q, i, 0)
    r = {i: p[i] if p[i] & 1 else q[i] for i in h}
    r[x], r[k] = p[k], q[0] ^ 2
    r[10], r[11] = r[3] ^ 2, r[k]
    proper(full, r)
    check(sum((p[i] ^ r[i]) & 1 for i in h) == 2)
    print("filled disk", "".join(str(r[i]) for i in range(len(r))))
    print("extra diagonal forces an odd triangle", 0, w, y)


if __name__ == "__main__":
    main()
