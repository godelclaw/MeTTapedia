"""An overlapping cover and an odd-path obstruction on one sphere.

The sphere and the two earlier opposite witnesses are from
phase_layer_pivot. The first opening admits an overlapping cover,
but the earlier witnesses give a partition that cannot be used.
The second opening admits no such cover in any partition.
"""

import networkx as nx

from augment import check
from phase_layer_pivot import BOTTOM, P, Q, TOP, Z, check_geometry, read


def proper(h, p):
    check(set(h) == set(p) and set(p.values()) <= set(range(4)))
    check(all(p[i] != p[j] for i, j in h.edges()))


def mask(p):
    return {i: (p[i] & 1) for i in p}


def trace(p, z):
    return "".join(str(p[i]) for i in z)


def covered(g, h):
    # At corner 8, the earlier 1/2 chain has neighbours of both
    # colours even though the other corner admits the move.
    for s in (P, Q):
        p = read(s, h)
        bits = {i: int(c in (0, 3)) for i, c in p.items()}
        check(trace(bits, Z) == "110001")
        check({p[4], p[13]} == {1, 2} and h.subgraph([8, 4, 13]).size() == 3)
        check({i for i in h[7] if bits[i] != bits[7]} == {2})

    # Change the partition. Give both roots to each side in turn.
    outside = "213302---0121312-03302231301"
    both = {i: int(c) for i, c in enumerate(outside) if c != "-"}
    p, q = {**both, 8: 2, 7: 0}, {**both, 8: 1, 7: 1}
    proper(h, p)
    proper(h, q)
    check(trace(mask(p), Z) == "010001" and trace(mask(q), Z) == "110101")
    check(all(mask(p)[i] == 0 or mask(q)[i] == 1 for i in h))
    even = h.subgraph(i for i in h if q[i] % 2 == 0)
    component = nx.node_connected_component(even, Z[2])
    check(component == {0})
    r = {i: c ^ (2 if i in component else 0) for i, c in q.items()}
    check(trace(r, Z) == "130123")
    full = {**r, TOP: 2, BOTTOM: 0}
    proper(g, full)
    print("new cover, switch one component, full colouring", trace(full, range(len(g))))
    return full


def impossible(g, full):
    u, v = 5, 10
    z = (4, 1, 2, 9, 19, 15)
    check(set(g[u]) == set(z[:4]) | {v})
    check(set(g[v]) == set(z[3:] + z[:1]) | {u})
    check(all(g.has_edge(z[i - 1], z[i]) for i in range(6)))
    path = (1, 3, 8, 13, 14, 15)
    h = g.subgraph(set(g) - {u, v})
    check(set(h[z[0]]) == set(path))
    check(path[0] == z[1] and path[-1] == z[5] and (len(path) - 1) % 2 == 1)
    check(all(h.has_edge(x, y) for x, y in zip(path, path[1:])))
    # Each edge with 4 forms a triangle. As 4 belongs to both
    # bipartite pieces, its endpoints must be in opposite pieces.
    # Positions 1 and 5 belong to the same piece. Five steps cannot join them.
    proper(g, full)
    print("no cover on the second opening, odd path", path, "around", z[0])


if __name__ == "__main__":
    graph, exterior = check_geometry()
    impossible(graph, covered(graph, exterior))
