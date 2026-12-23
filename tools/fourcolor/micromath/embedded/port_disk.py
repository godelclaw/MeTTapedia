"""Move one opening, retaining the actual field. Test the six-side bound."""
import networkx as nx

from four_port import FIRST, RETURN, TRAPPED, Opening, check, dual, edge, inputs
from port_dual import Dual


def rescue():
    g = dual(RETURN)
    f, h, k = inputs(g, (*TRAPPED, 189639174165484434293906))
    src, dst = Opening(g, (1, 3)), Opening(g, (0, 2))
    t, goal = src.start(f, h), dst.start(f, k)
    rim = {edge(i, j) for i, j in zip(FIRST, FIRST[1:] + FIRST[:1])}
    d, e = Dual(src), Dual(dst)
    u, = {d.u, d.v} & {e.u, e.v}
    check(rim == {a for a, uv in zip(src.edges, d.arcs) if u in uv} | {src.mark})
    # Choose the unique centre translation that puts zero on the target.
    row = dict(zip(src.edges, t, strict=True))
    row[src.mark] = 0
    a = row[dst.mark]
    for b in rim:
        row[b] ^= a
    check(row[dst.mark] == 0)
    z = bytes(row[b] for b in dst.edges)
    p = bytearray(d.lift(t))
    p[u] ^= a
    check(e.read(p) == z)
    check(all((b == 1) == (c == 1) for b, c in zip(z, goal)))
    sizes = []
    for part in dst.physical(z, 1):
        if any(z[i] != goal[i] for i in part):
            check(all(z[i] != goal[i] for i in part))
            z = dst.replay(z, 1, part)
            sizes.append(len(part))
    check(z == goal)
    print("centre translation", a, "then fixed-matching components", sizes)
    dst.trace(z, [(2, 1), (1, 1), (3, 1)])


def sharpness():
    # Three cyclic rows of length seven. The lower pole is 21.
    g = nx.Graph()
    for r in range(3):
        for i in range(7):
            a, b = 7*r+i, 7*r+(i+1) % 7
            g.add_edge(a, b)
            if r:
                g.add_edges_from(((a-7, a), (b-7, a)))
            if r == 2:
                g.add_edge(a, 21)
    sphere = g.copy()
    sphere.add_edges_from((22, i) for i in range(7))
    check(nx.check_planarity(sphere)[0] and sphere.size() == 3*len(sphere)-6)
    check(min(dict(sphere.degree).values()) == 5)
    p = tuple(map(int, "0120323" "2032101" "3203230" "1"))
    comp = nx.node_connected_component(g.subgraph([i for i in g if p[i] < 2]), 1)
    q = tuple(v ^ int(i in comp) for i, v in enumerate(p))
    check(q[:7] == (1, 0, 2, 0, 3, 2, 3))

    def openings(row):
        check(all(row[i] != row[j] for i, j in g.edges))
        return {i for i in range(7) if len({row[j] for j in range(7) if j != i}) < 4}

    check(openings(p) == {1} and openings(q) == {0})
    print("one disk swap has disjoint sets of possible openings", openings(p), openings(q))


if __name__ == "__main__":
    rescue()
    sharpness()
