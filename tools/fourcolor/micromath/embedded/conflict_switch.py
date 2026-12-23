"""Reproduce the two phase switches and a control requiring the opposite choice.

The primal inputs below are upper adjacency lists of spherical triangulations
obtained by changing diagonals from the seed in local_clock.py. Matchings are
indexed by bit masks in lexicographic edge order as in site_orbit.exchange.
The replay deliberately enumerates whole partners to check the smaller
path and cut inputs of the Lean proof.
"""


import networkx as nx

from augment import check, edge, edges, geometry, remainder, short_separators
from site_orbit import compare_lean, dual, exchange, packed, rotation_fields
from twin_cut import FACES, example


SQUARE = (
    (1, 2, 3, 4, 12), (2, 4, 5, 6), (6, 7, 12, 21), (4, 10, 12, 13, 14), (5, 14),
    (6, 14, 15, 16), (7, 16), (8, 16, 17, 21, 24, 26), (9, 10, 11, 17, 18, 21),
    (11, 18, 19, 20), (11, 12, 13, 21, 22), (20, 22), (21,), (14, 15, 22, 23),
    (15,), (16, 23, 26, 27), (26,), (18, 24, 25), (19, 25), (20, 23, 25),
    (22, 23), (), (23,), (25, 27), (25, 26, 27), (27,), (27,), (),
)
SPARE = (
    (1, 2, 3, 4, 5, 9, 10), (5, 6, 8, 9), (3, 10, 11, 12), (4, 12, 13, 14),
    (5, 14, 15), (6, 15, 16), (7, 8, 16), (8, 16, 17, 18, 24), (9, 18),
    (10, 18, 19, 20), (11, 20), (12, 20, 21), (13, 21), (14, 21, 22),
    (15, 22, 23), (16, 23, 24, 26), (24,), (18, 24, 25, 26), (19, 25),
    (20, 25, 27), (21, 22, 23, 27), (22,), (23,), (26, 27), (26,), (26, 27), (27,), (),
)


class Switch:
    def __init__(self, g, start, x, loop, conflict):
        self.g, self.start, self.x, self.y = g, start, x, loop[0]
        self.vs = range(len(g))
        self.slots = [sorted(g[v]) for v in self.vs]
        self.mark = edge(x, self.y)
        d = geometry(g)
        check(min(map(d.degree, d)) == 5 and len(g) == 52)
        check(set(short_separators(g, d)) == {(5, (5, 47))})
        check(any(info['primal'] == self.mark and 5 in (d.degree(a), d.degree(b))
                  for a, b, info in d.edges(data=True)))
        self.full, self.partners, self.sites, self.terminal = exchange(g)
        self.a, self.b = sorted(self.partners[self.mark][start])
        self.orbit = nx.node_connected_component(self.partners[self.mark], start)
        check(not self.orbit & self.terminal)
        self.z = self.free(start)
        ring = edges(loop + loop[:1])
        check(len(set(loop)) == len(loop) and set(loop).isdisjoint(self.component(start, x)))
        check(all(g.has_edge(*e) for e in ring))
        check(ring & self.full[start] == edges_on_pairs(loop[1:]))
        self.cycle = edges_of_component(g, self.full[start], self.z)
        check(self.full[self.a] ^ self.full[self.b] == self.cycle)
        missing = {next(iter(ring & self.full[k])) for k in (self.a, self.b)}
        check(all(len(ring & self.full[k]) == 1 for k in (self.a, self.b)))
        check(missing == set(conflict) and missing <= self.cycle)
        check(len(set().union(*conflict)) == 4)

    def component(self, k, v):
        return nx.node_connected_component(remainder(self.g, self.full[k]), v)

    def free(self, k):
        return set(self.g) - self.component(k, self.x) - self.component(k, self.y)

    def winners(self, k):
        return {t for t in self.sites[k] if self.terminal.intersection(self.partners[t][k])}

    def code(self, k):
        mate = {a: b for e in self.full[k] for a, b in (e, e[::-1])}
        return packed(self.slots[i].index(mate[i]) for i in self.vs)

    def label(self, k):
        left, right = self.component(k, self.x), self.component(k, self.y)
        check(left.isdisjoint(right))
        return packed(0 if i in left else 1 if i in right else 2 for i in self.vs)

    def depth(self, k, bits, z=None):
        roots = [self.x, self.y]
        if z is not None:
            roots.append(z)
        ds = nx.multi_source_dijkstra_path_length(remainder(self.g, self.full[k]), roots, weight=None)
        return packed((ds[i] for i in self.vs), bits)

    def project(self, k, t, h):
        # Keep the whole old choice outside the two marked components.
        free = self.free(k)
        agree = [l for l in self.partners[t][k]
                 if all(free.isdisjoint(e) for e in self.full[h] ^ self.full[l])]
        check(len(agree) == 1)
        return agree[0]


def edges_on_pairs(path):
    return {edge(a, b) for a, b in zip(path[::2], path[1::2], strict=True)}


def edges_of_component(g, matching, vertices):
    h = remainder(g, matching).subgraph(vertices)
    check(nx.is_connected(h) and all(h.degree(v) == 2 for v in h))
    return {edge(a, b) for a, b in h.edges}


def confined():
    loop = (27, 10, 11, 30, 32, 46, 35, 34, 37, 47, 48, 50, 51, 45, 44, 31, 28)
    s = Switch(example(), 171307275568077460751498, 25, loop, ((11, 30), (34, 35)))
    f, a, b = keys = (s.start, s.a, s.b)
    check(s.orbit == set(keys) and s.label(a) == s.label(b))
    region = set(loop) | s.z
    for k in keys:
        check(all(s.z.isdisjoint(e) and not region.issuperset(e) for e in s.sites[k]))
        check(s.winners(k))
    pent = (27, 25, 26, 29, 28)
    compare_lean('LocalTwinConflict', [
        rotation_fields(s.g, FACES + (pent,))[-1], *map(s.code, keys), *map(s.label, keys),
        s.depth(f, 4, 9), s.depth(a, 4), s.depth(b, 4),
    ])
    cuts = []
    check(s.sites[a] == s.sites[b])
    for k, preferred in ((a, (36, 37)), (b, (28, 29))):
        for t in ((36, 37), (28, 29), (12, 16)):
            l, = s.partners[t][k]
            check((l in s.terminal) == (t in (preferred, (12, 16))))
            if l not in s.terminal:
                side = s.component(l, t[0])
                cuts.append(packed((v in side for v in s.vs), 1))
    compare_lean('LocalTwinTrace', cuts)
    print('Confined orbit 3, no new internal mark. Common exit 12--16.')


def square():
    loop = (21, 20, 29, 43, 45, 47, 46, 32, 31, 26, 25, 27, 28)
    s = Switch(dual(SQUARE), 86277899310021661755154, 9, loop, ((25, 27), (32, 46)))
    f, a, b = s.start, s.a, s.b
    j, = s.orbit - {f, a, b}
    keys = f, a, b, j
    check(s.label(f) == s.label(j) and s.label(a) == s.label(b))
    check(s.free(a).isdisjoint(s.z) and len(s.free(a)) == len(s.z) == 8)
    check(s.full[f] ^ s.full[j] == edges_of_component(s.g, s.full[a], s.free(a)))
    check(set(loop).isdisjoint(s.free(a)))
    check(all(s.full[l] & s.full[r] == {s.mark} for l in (f, j) for r in (a, b)))
    check(not any(s.winners(k) for k in (f, a, b)) and s.winners(j) == {(1, 6)})
    check(s.sites[f] == s.sites[j] and s.sites[a] == s.sites[b])
    check(s.project(j, (1, 6), a) in s.terminal)
    # Changing the initial mark is a different problem.
    check(all(s.winners(k) for t in s.sites[f] - {s.mark} for k in s.partners[t][f]))
    columns = [packed((row[t] for row in s.slots), 6) for t in range(3)]
    compare_lean('LocalPhaseSquareMap', columns + rotation_fields(s.g, ((9, 10, 34, 28, 21),)))
    compare_lean('LocalPhaseSquare', [
        *map(s.code, keys), s.label(f), s.label(a),
        *(s.depth(k, 5, 25 if k in (f, j) else 23) for k in keys),
    ])
    walls = []
    for k in (f, a, b):
        check(len(s.sites[k]) == 7)
        for t in sorted(s.sites[k]):
            candidates = [s.project(k, t, h) for h in ((a, b) if k == f else (f, j))]
            check(set(candidates) == set(s.partners[t][k]))
            for l in candidates:
                side = s.component(l, t[0])
                check(t[1] not in side)
                walls.append(packed((v in side for v in s.vs), 1))
    compare_lean('LocalPhaseSquareDecision', walls)
    print('Square orbit 4, 42 cuts. First mark 9--21 costs 3 exchanges. Other marks cost 2.')


def only_spare():
    s = Switch(dual(SPARE), 191368113431836220785708, 7, (0, 1, 6, 3, 2, 4, 5),
               ((2, 4), (3, 6)))
    check(len(s.sites[s.start]) == 9 and not s.winners(s.start))
    check(not s.free(s.a) and not s.free(s.b))
    check(s.winners(s.a) == {(4, 13), (14, 15), (34, 35)})
    check(s.winners(s.b) == {(13, 17), (36, 37)})
    for k in (s.a, s.b):
        check(s.winners(k) <= s.cycle)
        check(all(any(set(t) <= s.component(s.start, v) for t in s.sites[k])
                  for v in (s.x, s.y)))
    print('Opposite control, both old cycles offer sites but only the spare cycle wins.')


if __name__ == '__main__':
    confined()
    square()
    only_spare()
