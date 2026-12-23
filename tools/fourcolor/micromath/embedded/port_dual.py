"""Exchange components on the two sides of an opened spherical map.

Each check starts with a named field. Translation of one shore is
decomposed into vertex Kempe swaps. In the other direction a vertex
component boundary is decomposed into whole edge components. Both
decompositions check all intermediate fields.
"""
from collections import Counter
import networkx as nx

from four_port import (Opening, RETURN, TRAPPED, SQUARE, ORBIT, check, count_named,
                       dual, edge, geometry, inputs)


class Dual:
    def __init__(self, op):
        self.op = op
        g = geometry(op.g)
        spans = {d["primal"]: (u, v) for u, v, d in g.edges(data=True)}
        self.u, self.v = spans[op.mark]
        self.arcs = [spans[e] for e in op.edges]
        self.index = {edge(u, v): i for i, (u, v) in enumerate(self.arcs)}
        g.remove_edge(self.u, self.v)
        self.g = g
        self.tree = list(nx.bfs_edges(g, self.u))
        check(len(self.tree) == len(g) - 1)
        self.others = []
        for i, j in op.sides:
            w, = set(self.arcs[i]) & set(self.arcs[j])
            check({self.u, self.v, w} == set(self.arcs[i] + self.arcs[j]))
            self.others.append(w)
        check(len({self.u, self.v, *self.others}) == 4)

    def lift(self, t):
        p = [0]*len(self.g)
        for u, v in self.tree:
            p[v] = p[u] ^ t[self.index[edge(u, v)]]
        check(self.read(p) == t)
        return bytes(p)

    def read(self, p):
        t = bytes(p[u] ^ p[v] for u, v in self.arcs)
        check(self.op.verify(t) == (p[self.u] != p[self.v]))
        w, z = self.others
        check((len(set(self.op.word(t))) == 1) ==
              (p[self.u] == p[self.v] and p[w] == p[z]))
        return t

    def chains(self, p, a):
        # The components in each of the two complementary colour pairs.
        h = nx.Graph()
        h.add_nodes_from(self.g)
        h.add_edges_from((u, v) for u, v in self.arcs if p[u] ^ p[v] == a)
        return list(nx.connected_components(h))

    def test(self, t, counts):
        p = self.lift(t)
        for a in (1, 2, 3):
            parts = list(self.op.physical(t, a))
            chains = self.chains(p, a)
            if p[self.u] == p[self.v]:
                blocked = any({self.u, self.v} <= c for c in chains)
                can_finish = any(self.op.verify(self.op.flip(t, a, s)) for s in parts)
                check(blocked != can_finish)
            for s in parts:
                z = self.op.replay(t, a, s)
                q = self.lift(z)
                shore = {i for i in self.g if q[i] != p[i]}
                check(all(p[i] ^ q[i] == a for i in shore))
                row = bytearray(p)
                n = 0
                for c in chains:
                    if c & shore:
                        check(c <= shore and c in self.chains(row, a))
                        for i in c:
                            row[i] ^= a
                        self.read(row)
                        n += 1
                check(row == q)
                counts["edge to vertex", n] += 1
            for c in chains:
                q = bytes(b ^ a if i in c else b for i, b in enumerate(p))
                z = self.read(q)
                cut = {i for i, (u, v) in enumerate(self.arcs) if (u in c) != (v in c)}
                row = t
                n = 0
                for s in parts:
                    if s & cut:
                        check(s <= cut)
                        row = self.op.replay(row, a, s)
                        n += 1
                check(row == z)
                counts["vertex to edge", n] += 1


def main():
    counts = Counter()
    for diagram, xy, pair, steps in [
        (SQUARE, (9, 21), (86277899310021661755154, 189532911248690653698241),
         [(2, 0), (1, 0), (3, 13), (2, 8)]),
        (ORBIT, (35, 37), (834762772814806132069921, 1257090704187621778942218),
         [(3, 9), (2, 10)]),
        (RETURN, (1, 3), TRAPPED, [])]:
        op = Opening(dual(diagram), xy)
        t = op.start(*inputs(op.g, pair))
        d = Dual(op)
        if steps:
            d.test(t, counts)
            for a, r in steps:
                s, = [s for s in op.physical(t, a)
                      if min({v for k in s for v in op.edges[k]} - set(xy)) == r]
                t = op.replay(t, a, s)
                d.test(t, counts)
            check(op.verify(t))
        else:
            depth, states, _ = count_named(op, t)
            check(depth is None and len(states) == 36)
            for z in states:
                d.test(z, counts)
    print("lifts by direction and number of components", sorted(counts.items()))
    check(all(any(k == name and n > 1 for k, n in counts)
              for name in ("edge to vertex", "vertex to edge")))


if __name__ == "__main__":
    main()
