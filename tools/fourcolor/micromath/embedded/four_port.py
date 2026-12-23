"""Reproduce the four-port exchanges, the closed class and the pentagon pivot.

Start with two perfect matchings meeting on the marked edge. Search by
component on edge indices, then replay on the graph with four new leaves.
Colours 1, 2, 3 are the nonzero elements of the Klein group. The compact
rows used in Lean include the unique missing edge as zero.
"""
from collections import Counter, deque
from itertools import permutations

import networkx as nx

from augment import check, edge, geometry, short_separators
from conflict_switch import SQUARE, SPARE, example
from site_orbit import compare_lean, dual, exchange, packed, rotation_fields

# Upper rows of a triangulation obtained by diagonal flips from SQUARE.
RETURN = (
    (1, 2, 3, 4, 12), (2, 4, 5, 6), (6, 7, 12, 21), (4, 10, 12, 14),
    (5, 14), (6, 14, 15, 16), (7, 16), (8, 16, 17, 21, 24, 26),
    (9, 11, 17, 18, 21), (11, 18, 19, 20), (11, 12, 13, 14, 21, 22),
    (20, 21, 22), (21,), (14, 15, 22, 23, 27), (15,), (16, 26, 27),
    (26,), (18, 24, 25), (19, 25), (20, 23, 25), (22, 23), (), (23,),
    (25, 27), (25, 26, 27), (27,), (27,), ())
TRAPPED = (13394679831166913878538, 189513938067048025514028)
FIRST = (1, 3, 4, 2, 0)
SECOND = (3, 1, 6, 14, 11)


def normal(t):
    m = {}
    return bytes(m.setdefault(v, len(m)+1) for v in t)


def chart(g, mark, expected):
    d = geometry(g)
    check(set(short_separators(g, d)) == {(5, (5, len(g)-5))})
    contact, = [sorted([len(d[a]), len(d[b])]) for a, b, e in d.edges(data=True)
                if e['primal'] == mark]
    check(contact == expected)


class Opening:
    def __init__(self, g, mark):
        x, y = mark
        check(x < y and g.has_edge(x, y) and not set(g[x]) & set(g[y]))
        self.g, self.mark = g, mark
        self.edges = sorted({edge(*e) for e in g.edges} - {mark})
        self.index = {e: k for k, e in enumerate(self.edges)}
        self.sides = [[self.index[edge(i, j)] for j in sorted(g[i]) if j != other]
                      for i, other in (mark, mark[::-1])]
        self.triples = [[self.index[edge(i, j)] for j in g[i]] for i in g if i not in mark]

        def tip(i, j):
            return (i, j) if i in mark else i

        ext = nx.Graph()
        for k, (i, j) in enumerate(self.edges):
            ext.add_edge(tip(i, j), tip(j, i), index=k)
        check(len(ext) == len(g)+2 and all(len(ext[v]) == (1 if isinstance(v, tuple) else 3)
                                          for v in ext))
        self.ext = ext

    def start(self, f, h):
        check(f & h == {self.mark} and nx.is_perfect_matching(self.g, f)
              and nx.is_perfect_matching(self.g, h))
        t = bytes(1 if e in f else 2 if e in h else 3 for e in self.edges)
        check(self.word(t) == (3, 3, 3, 3))
        return t

    def word(self, t):
        return tuple(t[i] for side in self.sides for i in side)

    def verify(self, t):
        check(len(t) == len(self.edges) and set(t) == {1, 2, 3})
        check(all(len({t[p] for p in row}) == 3 for row in self.triples))
        a, b, c, d = self.word(t)
        check(a ^ b == c ^ d)
        if a != b:
            result = dict(zip(self.edges, t, strict=True))
            result[self.mark] = a ^ b
            check(all({result[edge(i, j)] for j in self.g[i]} == {1, 2, 3} for i in self.g))
        return a != b

    def moves(self, t):
        for fixed in (1, 2, 3):
            adj = {i: [] for i, v in enumerate(t) if v != fixed}
            for row in self.triples:
                u, v = (k for k in row if t[k] != fixed)
                adj[u].append(v)
                adj[v].append(u)
            while adj:
                stack, piece = [next(iter(adj))], set()
                while stack:
                    i = stack.pop()
                    if i in adj:
                        piece.add(i)
                        stack.extend(adj.pop(i))
                yield fixed, frozenset(piece), self.flip(t, fixed, piece)

    @staticmethod
    def flip(t, fixed, piece):
        q = bytearray(t)
        for k in piece:
            q[k] ^= fixed
        return bytes(q)

    def physical(self, t, fixed):
        """Components with separate leaves, derived without the index search."""
        ext = nx.Graph((u, v, info) for u, v, info in self.ext.edges(data=True)
                       if t[info['index']] != fixed)
        for vs in nx.connected_components(ext):
            yield frozenset(w['index'] for _, _, w in ext.subgraph(vs).edges(data=True))

    def replay(self, t, fixed, piece):
        check(fixed in (1, 2, 3) and piece in self.physical(t, fixed))
        q = self.flip(t, fixed, piece)
        self.verify(q)
        return q

    def slots(self, t):
        f = dict(zip(self.edges, t, strict=True))
        f[self.mark] = 0
        return packed(f[edge(i, j)] for i in range(len(self.g)) for j in sorted(self.g[i]))

    def labels(self, t, fixed):
        part = nx.Graph()
        part.add_nodes_from(self.g)
        part.add_edges_from(e for k, e in enumerate(self.edges) if t[k] != fixed
                            and not set(e).intersection(self.mark))
        names, heights = {}, {}
        for vs in nx.connected_components(part):
            r = min(vs)
            heights.update(nx.single_source_shortest_path_length(part, r))
            names.update(dict.fromkeys(vs, r))
        return tuple(packed((x[i] for i in range(len(part))), 6) for x in (names, heights))

    def trace(self, t, steps):
        tags, height, rows = [], [], [self.slots(t)]
        sizes = []
        for a, r in steps:
            name, depth = self.labels(t, a)
            tags.append(name)
            height.append(depth)
            piece, = (s for s in self.physical(t, a)
                      if min({v for k in s for v in self.edges[k]} - set(self.mark)) == r)
            sizes.append(len(piece))
            check(not self.verify(t))
            t = self.replay(t, a, piece)
            rows.append(self.slots(t))
        check(self.verify(t))
        print('whole components', self.mark, sizes)
        return rows + tags + height

    def distances(self, full, pairs):
        """Stop exploring a branch at its first completion."""
        starts = {normal(self.start(full[i], full[j])) for i, j in pairs.edges}
        check(len(starts) == pairs.size())
        todo, seen = deque(starts), set(starts)
        graph, end = nx.Graph(), set()
        graph.add_nodes_from(starts)
        while todo:
            t = todo.popleft()
            for a, piece, h in self.moves(t):
                k = normal(h)
                graph.add_edge(t, k)
                if k not in seen:
                    seen.add(k)
                    if self.verify(k):
                        end.add(k)
                    else:
                        todo.append(k)
        dist = nx.multi_source_dijkstra_path_length(graph, end, weight=None) if end else {}
        for i, j in pairs.edges:
            t = self.start(full[i], full[j])
            while normal(t) in dist and dist[normal(t)]:
                n = dist[normal(t)]
                a, piece = next((a, s) for a, s, h in self.moves(t) if dist.get(normal(h)) == n-1)
                t = self.replay(t, a, piece)
            check(self.verify(t) == (normal(t) in dist))
        return {s: dist.get(s) for s in starts}


def count_named(op, start):
    """No quotient. Exhaust the full orbit on failure."""
    q, d, total = deque([start]), {start: 0}, 0
    while q:
        t = q.popleft()
        if op.verify(t):
            return d[t], d, total
        for a in range(1, 4):
            for piece in op.physical(t, a):
                total += 1
                u = op.flip(t, a, piece)
                if u not in d:
                    q.append(u)
                    d[u] = d[t] + 1
    return None, d, total


def matching_code(g, f):
    mate = {a: b for e in f for a, b in [e, e[::-1]]}
    return packed(sorted(g[i]).index(mate[i]) for i in range(len(g)))


def inputs(g, masks):
    labels = sorted(edge(*e) for e in g.edges)
    return [{e for k, e in enumerate(labels) if bits >> k & 1} for bits in masks]


def map_rows(g):
    return [packed((sorted(g[i])[t] for i in range(len(g))), 6) for t in range(3)] + \
        rotation_fields(g, (FIRST, SECOND))


def closed_rows(op, initial):
    # The first representative retains the names of the initial matching pair.
    states, lookup = [initial], {normal(initial): 0}
    names, heights, outcomes = [], [], []
    palette = [(0, *p) for p in permutations((1, 2, 3))]
    for t in states:
        check(not op.verify(t))
        for a in range(1, 4):
            tag, height = op.labels(t, a)
            names.append(tag)
            heights.append(height)
            steps = []
            for part in op.physical(t, a):
                q = op.flip(t, a, part)
                if normal(q) not in lookup:
                    lookup[normal(q)] = len(states)
                    states.append(q)
                j = lookup[normal(q)]
                p, = [k for k, row in enumerate(palette)
                      if all(row[u] == v for u, v in zip(states[j], q, strict=True))]
                r = min({v for k in part for v in op.edges[k]} - set(op.mark))
                steps.append(r + 64*(j + 8*p))
            check(len(steps) in (1, 2))
            outcomes.append(packed(sorted(steps + steps[:2-len(steps)]), 12))
    check(len(states) == 6)
    return ([op.slots(t) for t in states], names, heights, outcomes)


def controls(op, t):
    def reject(f):
        try:
            f()
        except ValueError:
            return
        raise AssertionError("accepted a broken component or port test")

    # The first exchange swaps only the left arms. Crossing the two
    # sides would give a spurious completion at this intermediate field.
    piece, = (s for s in op.physical(t, 2) if op.sides[0][0] in s)
    half = set(sorted(piece)[:len(piece)//2])
    reject(lambda: op.replay(t, 2, half))
    reject(lambda: op.verify(op.flip(t, 2, half)))
    other = next(s for s in op.physical(t, 2) if s != piece)
    reject(lambda: op.replay(t, 2, piece | other))
    q = op.replay(t, 2, piece)
    a, b, c, d = op.word(q)
    check(a == b and c == d and a != c)
    reject(lambda: check(op.verify(q) == (a != c)))


def travel(g, face, colours):
    """Return all starts and whether the deterministic movement closes."""
    seen = {}
    ring = [edge(i, j) for i, j in zip(face, face[1:] + face[:1], strict=True)]
    op = Opening(g, ring[0])
    t = colours
    while True:
        key = op.mark, t
        if key in seen:
            check(key == next(iter(seen)) and ring[0] == edge(*face[:2]))
            return seen, True
        seen[key] = tuple(ring)
        a, b = t[op.index[ring[1]]], t[op.index[ring[3]]]
        check(a != b and op.word(t) == (a,)*4)
        piece, = (s for s in op.physical(t, b) if op.index[ring[4]] in s)
        h = op.replay(t, b, piece)
        if op.verify(h):
            return seen, False
        before = dict(zip(op.edges, t, strict=True))
        before[op.mark] = 0
        after = dict(zip(op.edges, h, strict=True))
        after[op.mark] = 0
        check([before[e] for e in ring] == [0, a, a ^ b, b, a])
        check([after[e] for e in ring] == [0, a, a ^ b, b, a ^ b])
        for e in ring:
            after[e] ^= b
        check(all((before[e] in (0, b)) == (after[e] in (0, b)) for e in before))
        ring = ring[3:] + ring[:3]
        op = Opening(g, ring[0])
        t = bytes(after[e] for e in op.edges)
        check(after[op.mark] == 0 and not op.verify(t) and op.word(t) == (a,)*4)


def earlier_paths():
    square, twin, spare = dual(SQUARE), example(), dual(SPARE)
    data = []
    for g, mark, pair, steps in [
            (square, (9, 21), (86277899310021661755154, 189532911248690653698241),
             [(2, 0), (1, 0), (3, 13), (2, 8)]),
            (twin, (25, 27), (171307275568077460751498, 88254452492892761268564),
             [(2, 0), (1, 12), (2, 17)])]:
        op = Opening(g, mark)
        t = op.start(*inputs(g, pair))
        if g is square:
            controls(op, t)
        data += op.trace(t, steps)
    compare_lean('LocalPortExamples', data)
    total = Counter()
    for g, mark, size, face in [(square, (9, 21), 212, 8),
                                (twin, (25, 27), 97, 6), (spare, (0, 7), 192, 6)]:
        chart(g, mark, [5, face])
        full, by, _, _ = exchange(g)
        result = Opening(g, mark).distances(full, by[mark])
        check(len(result) == size)
        total.update(result.values())
    check(total == {1: 295, 2: 135, 3: 67, 4: 4})
    print("minimum switches on three marked examples", sorted(total.items()))

    for g, mark, pair in [
            (spare, (24, 41), (6518717574792658724914, 104197052733075100029249)),
            (twin, (14, 34), (39446349234604149416588, 163595563769891522353202))]:
        chart(g, mark, [5, 6])
        op = Opening(g, mark)
        depth, _, _ = count_named(op, op.start(*inputs(g, pair)))
        check(depth == 5)
        print("minimum switches at", mark, depth)


def return_example():
    g = dual(RETURN)
    mark = (1, 3)
    chart(g, mark, [5, 5])
    compare_lean('LocalPortReturnMap', map_rows(g))
    f, h, k = inputs(g, (*TRAPPED, 189639174165484434293906))
    data = [matching_code(g, m) for m in (f, h, k)]
    op = Opening(g, mark)
    t = op.start(f, h)
    for row in closed_rows(op, t):
        data += row
    data += [packed((0, *p)) for p in permutations((1, 2, 3))]
    shifted = Opening(g, (0, 2))
    data += shifted.trace(shifted.start(f, k), [(2, 1), (1, 1), (3, 1)])
    compare_lean('LocalPortReturn', data)
    depth, states, arcs = count_named(op, t)
    check(depth is None and len(states) == 36 and arcs == 168)
    check(len(set(map(normal, states))) == 6)
    for state in states:
        check({(a, s) for a, s, q in op.moves(state) if q in states} ==
              {(a, s) for a in range(1, 4) for s in op.physical(state, a)})
    full, by, _, _ = exchange(g)
    dist = op.distances(full, by[mark])
    check(Counter(dist.values()) == {1: 36, 2: 20, 3: 23, None: 2})
    trapped = {normal(w) for w in states if len(set(op.word(w))) == 1}
    check(trapped == {w for w in dist if dist[w] is None})
    print("fixed opening", mark, len(states), "named fields,", arcs, "moves,",
          len(trapped), "locked starts of", len(dist))
    paths = [travel(g, face, w) for w in trapped for face in (FIRST, SECOND)]
    check(not any(loop for _, loop in paths))
    lengths = sorted(len(path) for path, _ in paths)
    check(lengths == [4, 5, 6, 6])
    print("moving opening, steps to split on the two pentagons", lengths)


# A deformation of the disk in local_clock.py. The added vertex is
# inside the disk. Its boundary is still a pentagon.
ORBIT = (
    (1, 2, 3, 4, 5), (2, 5, 8, 10, 21), (3, 10, 11, 12), (4, 12, 13, 14),
    (5, 14, 15), (15, 16, 21), (7, 8, 16, 21, 24), (8, 17, 18, 24),
    (9, 10, 18, 21), (10, 18, 19, 20), (11, 20), (12, 20, 28), (13, 28),
    (14, 22, 28), (15, 22, 23), (16, 23), (21, 23, 24, 26), (18, 24, 25, 26),
    (19, 25), (20, 25, 27), (22, 23, 27, 28), (), (23, 28), (26, 27), (26,),
    (26, 27), (27,), (), ())


def orbit_example():
    g = dual(ORBIT)
    face = (35, 37, 50, 34, 33)
    mark = face[:2]
    chart(g, mark, [5, 5])
    plane, emb = nx.check_planarity(g)
    check(plane)
    check(list(face) == emb.traverse_face(*mark) or
          list(mark[::-1] + face[:1:-1]) == emb.traverse_face(*mark[::-1]))
    op = Opening(g, mark)
    t = op.start(*inputs(g, (834762772814806132069921, 1257090704187621778942218)))
    path, loop = travel(g, face, t)
    check(loop and len(path) == len({(m, normal(u)) for m, u in path}) == 40)
    dist = Counter(count_named(Opening(g, m), v)[0] for m, v in path)
    check(dist == {2: 26, 3: 14})
    print("deterministic orbit", len(path), "fixed-mark distances", sorted(dist.items()))
    op.trace(t, [(3, 9), (2, 10)])


if __name__ == '__main__':
    earlier_paths()
    return_example()
    orbit_example()
