"""An octagon with one distant reverse change, and a nonplanar control.

The first disk closes to a triangulation with degree-four vertices.
It tests the two-partition lemma without the minimum-degree condition.
A second distant change would have to use the same four leads.
"""

from itertools import product

import networkx as nx

from phase_layer_turn import check, proper


X = 6
RING = (4, 7, 8, 5, 9, 1, 2, 10)


def run(duplicate):
    h = nx.cycle_graph(6)
    nx.add_cycle(h, RING)
    h.add_edges_from((X, i) for i in RING)
    h.add_edges_from(((0, 9), (3, 10), (12, 8), (13, 5), (12, 13), (4, 13)))
    p = dict(enumerate((0, 3, 2, 1, 2, 3, 0, 1, 2, 2, 3, 3, 0, 1)))
    q = dict(enumerate((0, 3, 2, 1, 2, 3, 1, 3, 0, 2, 3, 0, 2, 1)))
    reverse = [11, 14] if duplicate else [11]
    for y in reverse:
        h.add_edges_from((y, i) for i in (4, 7, 12, 13))
        p[y], q[y] = 3, 0
    if not duplicate:
        h.add_edges_from(((7, 12), (5, 12)))
    check(set(h[X]) == set(RING))
    d = h.copy()
    d.add_edges_from((15, i) for i in (0, 1, 2, 3, 16))
    d.add_edges_from((16, i) for i in (0, 3, 4, 5))
    check(d.number_of_edges() == 3*len(d)-6-int(duplicate))
    check(nx.check_planarity(d)[0] != duplicate)
    check(nx.check_planarity(h)[0] != duplicate)

    proper(h, p)
    proper(h, q)
    changed = [X, *reverse]
    check({i for i in h if (p[i] ^ q[i]) & 1} == set(changed))
    for label, colour, row in ((0, p, (0, 2, 4)), (1, q, (3, 5, 1))):
        root, a, b = row
        layer = h.subgraph([i for i in h if colour[i] % 2 == label])
        check(colour[root] != colour[a] == colour[b])
        check(set(row) <= nx.node_connected_component(layer, root))
    for mask in product((0, 1), repeat=len(changed)):
        mixed = p.copy()
        for i, t in zip(changed, mask, strict=True):
            mixed[i] = (p, q)[t][i]
        viable = all(nx.is_bipartite(h.subgraph([i for i in h if mixed[i] % 2 == bit]))
                     for bit in (0, 1))
        check(viable == (len(set(mask)) == 1))

    # Each common component meets the wheel in a single position.
    stable = nx.Graph()
    stable.add_nodes_from(set(h)-set(changed))
    for i, j in h.edges:
        if i in stable and j in stable and (p[i] ^ p[j]) % 2 == 0:
            stable.add_edge(i, j)
    for y in reverse:
        leads = [c for c in nx.connected_components(stable) if c & set(h[y]) and c & set(h[X])]
        check(len(leads) == 4 and all(len(c & set(RING)) == 1 for c in leads))
        ports = {next(iter(c & set(RING))) for c in leads}
        check(ports == set(RING[:4]))
        check({(p[i] % 2, p[i] == q[i]) for i in ports} == set(product((0, 1), repeat=2)))
    if duplicate:
        minor = nx.contracted_nodes(h, 8, 12, self_loops=False)
        minor = nx.contracted_nodes(minor, 5, 13, self_loops=False)
        check(all(minor.has_edge(u, v) for u in changed for v in RING[:4]))
        print("two distant changes give a K(3,4) minor")
        return
    repaired = {**p, 9: 1, 0: 2, 3: 3, 10: 1, 15: 0, 16: 1}
    proper(d, repaired)
    check({i for i in h if (p[i] ^ repaired[i]) & 1} == {9})
    print("one distant change, full repair outside the disagreement", sorted(repaired.items()))


if __name__ == "__main__":
    run(False)
    run(True)
