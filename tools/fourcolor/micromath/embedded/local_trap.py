"""One spare pair changes reachability on a normalized spherical graph.

Find every non-worsening radius-two first step and check the obstruction
by an independent Boolean statement. Edge indices are lexicographic.
The graph was selected with plantri (Brinkmann and McKay).
"""

from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path
from random import Random
from struct import iter_unpack, unpack_from

import networkx as nx

from augment import check, edge, geometry, short_separators
from layer_laws import Law
from local_reach import all_matchings, members, signs
from midpoint import prove_laws

# The bipartite remainder is a theta with ends 20 and 31.
STRANDS = ((20, 12, 5, 11, 10, 18, 26, 31),
           (20, 19, 27, 28, 29, 31),
           (20, 21, 13, 6, 2, 0, 1, 4, 9, 3, 8, 15, 7, 14, 22, 23, 24, 16, 17, 25, 30, 31))
PAIRS = ((0, 3), (1, 5), (2, 7), (4, 10), (6, 12), (8, 16), (9, 17), (11, 19),
         (13, 14), (15, 23), (18, 25), (21, 28), (22, 29), (24, 30), (26, 27))
GRAPH = nx.Graph(PAIRS)
for branch in STRANDS:
    nx.add_path(GRAPH, branch)
EDGES = sorted(edge(x, y) for x, y in GRAPH.edges)
START = sum(1 << EDGES.index(e) for e in PAIRS)
# XOR masks of the three steps, with ranks 2, 4, 2, 0.
ESCAPE = (269223556, 25223234, 141841028612096)
DIRECT = 70643714383872


def samples():
    check(set(short_separators(GRAPH, geometry(GRAPH))) == {(5, (5, 27))})
    check(len(EDGES) == 48 and set(GRAPH) == set(range(32)))
    dist = dict(nx.all_pairs_shortest_path_length(GRAPH))

    def radius(delta):
        return min(max(dist[v][x] for i in members(delta) for x in EDGES[i]) for v in GRAPH)

    def verify(m, rank):
        check(32 - 2*m.bit_count() == rank)
        check(nx.is_matching(GRAPH, [EDGES[i] for i in members(m)]))
        check(list(signs(GRAPH, EDGES, m)))

    verify(START, 2)
    m = START
    for step, rank in zip(ESCAPE, (4, 2, 0), strict=True):
        check(radius(step) <= 2)
        m ^= step
        verify(m, rank)
    check(radius(DIRECT) == 3)
    verify(START ^ DIRECT, 0)
    # Keep every crossing edge fixed, including matches from outside
    # to the inner boundary of the ball.
    candidates = set()
    for c in GRAPH:
        ball = {v for v in GRAPH if dist[c][v] <= 2}
        keep = sum(1 << i for i in members(START) if not set(EDGES[i]) <= ball)
        free = ball - {v for i in members(keep) for v in EDGES[i]}
        candidates.update(keep | b for b in all_matchings(GRAPH.subgraph(free), EDGES)
                          if (keep | b).bit_count() >= START.bit_count())
    check(len(candidates) == 37)
    check({m for m in candidates if list(signs(GRAPH, EDGES, m))} == {START})
    print('36 alternatives ruled out. One pair of slack suffices. Direct repair radius three.')
    return candidates


class Trap(Law):
    """Quantify all occupancies and all sign choices at once."""

    def __init__(self, terms, name):
        super().__init__(terms, name)
        pairs = list(range(2, 50))
        q = list(range(50, 82))
        incident = [[t for e, t in zip(EDGES, pairs, strict=True) if x in e]
                    for x in range(32)]
        hits = [-self.both(a, b) for row in incident for a, b in combinations(row, 2)]
        vacant = [-self.any(row) for row in incident]
        one = two = three = -1
        for v in vacant:
            three = self.any([three, self.both(two, v)])
            two = self.any([two, self.both(one, v)])
            one = self.any([one, v])
        delta = [(-t if e in PAIRS else t) for e, t in zip(EDGES, pairs, strict=True)]
        balls = []
        for x in range(32):
            near = {x, *GRAPH[x]}
            ball = near | {v for i in near for v in GRAPH[i]}
            balls.append(-self.any(t for (u, v), t in zip(EDGES, delta, strict=True)
                                   if u not in ball or v not in ball))
        colour = [self.any([t, self.xor(q[x], q[y])])
                  for t, (x, y) in zip(pairs, EDGES, strict=True)]
        small = [1] + [-1]*4
        for bit in delta:
            for i in range(4, 0, -1):
                small[i] = self.any([small[i], self.both(small[i-1], bit)])
        limit = self.any(balls) if name == "radius" else -small[-1]
        self.finish([-self.any(-t for t in hits), -three, self.any(delta),
                     limit, -self.any(-t for t in colour)])


def inspect(blob, cases):
    check([c.n for c in cases] == ["radius", "width"])
    end = 24 + 32*unpack_from("<Q", blob, 16)[0]
    defs = list(iter_unpack("<4Q", blob[24+32*22:end]))
    root = unpack_from("<QQQ", blob, end)[2]
    dist = dict(nx.all_pairs_shortest_path_length(GRAPH))
    rng = Random(107)
    points = [(m, rng.getrandbits(32)) for m in sorted(samples())]
    for m in (START, START ^ DIRECT, START ^ ESCAPE[0]):
        points.extend((m, p) for p in signs(GRAPH, EDGES, m))
    points.extend((rng.getrandbits(48), rng.getrandbits(32)) for _ in range(32))

    def tree(t):
        k = (len(t)+1)//2
        return t[0] if len(t) == 1 else (tree(t[:k]), tree(t[k:]))

    for m, p in points:
        bits = [m >> i & 1 for i in range(48)] + [p >> i & 1 for i in range(32)] + [0]*4
        val = {0: tree(bits[:42]), 1: tree(bits[42:]), 8: 1}
        for z, op, i, j in defs:
            if op in (5, 6):
                check(i == j)
                val[z] = val[i][op-5]
            elif op == 2:
                check(i == j)
                val[z] = 1-val[i]
            else:
                check(op == 3)
                val[z] = val[i] & val[j]
        edges = [EDGES[i] for i in members(m)]
        diff = {v for i in members(m ^ START) for v in EDGES[i]}
        expected = [nx.is_matching(GRAPH, edges), len({v for e in edges for v in e}) >= 30,
                    m != START, any(all(dist[c][v] <= 2 for v in diff) for c in GRAPH),
                    all((p >> x ^ p >> y) & 1 for x, y in set(EDGES) - set(edges))]
        for c in cases:
            if c.n == "width":
                expected[3] = (m ^ START).bit_count() <= 3
            check(expected == [val[c.sym(t)] for t in c.constraints])
        check(val[root] == 1)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    prove_laws(args.micromath, args.curriculum, args.dk, args.output, 8,
               lambda terms: [Trap(terms, "radius"), Trap(terms, "width")], inspect,
               lambda cs: cs[0].sym(cs[0].constraints[2]))
