"""Sharp editing thresholds in a ring of 38-vertex sheets.

The two Micromath results quantify over arbitrary edge choices. They
apply also when the rest of the map is unknown. The Python controls
read the rotations and replay the three local tours from Lean source.
"""

from argparse import ArgumentParser
from ast import literal_eval
from itertools import combinations, pairwise
from pathlib import Path
from random import Random
import re
from struct import iter_unpack, unpack_from

import networkx as nx

from augment import check, edge
from layer_laws import Law
from midpoint import prove_laws

LEX = Path(__file__).resolve().parents[4] / 'lean/fourcolor-classical/MettapediaFourColor'
CUT = ((2, 0), (7, 8), (23, 15))
SHIFT = {0, 1, 3, 4, 8, 9, 15, 16}
PENTAGONS = ((12, 5, 11, 19, 20), (11, 18, 26, 27, 19),
             (18, 10, 17, 25, 26), (26, 25, 32, 33, 27),
             (32, 36, 37, 34, 33), (31, 30, 35, 37, 36),
             (23, 22, 29, 35, 30), (14, 13, 21, 29, 22),
             (2, 6, 13, 14, 7), (0, 2, 7, 8, 3),
             (1, 0, 3, 9, 4), (9, 3, 8, 15, 16))
CYCLES = [set(edge(x, y) for x, y in pairwise(p+p[:1])) for p in PENTAGONS]
INITIAL = {(2, 7), (3, 9), (11, 19), (22, 29), (25, 26), (36, 37)}
KEEP = {(11, 19), (25, 26), (36, 37)}
BOTH = {27, 32}
ARMS = {(19, 27), (26, 27), (27, 33), (25, 32), (32, 33), (32, 36)}
RIM = sorted(set.union(*CYCLES))
LOCAL = sorted(KEEP | ARMS)


def source():
    lean = (LEX / 'LocalCrown.lean').read_text()
    table = lean.split('![![', 1)[1].split(']] x j', 1)[0]
    rows = literal_eval('[[%s]]' % table.replace('!', ''))
    check(len(rows) == 38 and len(RIM) == 47 and len(LOCAL) == 9)
    g = nx.Graph((x, y) for x, row in enumerate(rows) for y in row)
    check(all(set(g[x]) == set(row) and len(row) == 3 for x, row in enumerate(rows)))
    check(ARMS == {edge(i, j) for i in BOTH for j in g[i]})
    for p in PENTAGONS:
        for i, x in enumerate(p):
            check(rows[x][(rows[x].index(p[i-1])+1) % 3] == p[(i+1) % 5])
    for x, y in RIM:
        check(g.has_edge(x, y))
        check(int(x in SHIFT) + int((x, y) in CUT) == int(y in SHIFT) + int((y, x) in CUT))
    prices = [(13-j, j) for j in range(1, 7)]
    weights = {e: sum(w for w, c in zip(sum(prices, ()), CYCLES, strict=True)
                      if e in c) for e in RIM}
    check(max(weights.values()) == 13 and {e for e in RIM if weights[e] == 13} == INITIAL)
    g.remove_edges_from(CUT)
    return g


def record(m):
    return sum(next((y if x == i else x for x, y in m if i in (x, y)), i)*100**i
               for i in range(38))


def tours():
    g = source()
    text = (LEX / 'LocalCrownSchedules.lean').read_text()
    dist = dict(nx.all_pairs_shortest_path_length(g))
    init = 216749620878
    check({edge(x, y) for x, y in g.edges if (init >> x ^ init >> y) & 1 == 0} == INITIAL)
    pins = sum(1 << x for e in CUT for x in e)
    check(all((init >> x ^ init >> y) & 1 for x, y in CUT))
    finish = set()
    for name, width, radius, credit, length in [('strict', 3, 2, 0, 13),
                                                ('neutral', 2, 1, 0, 17),
                                                ('single', 1, 1, 1, 31)]:
        src = text.split('def '+name+'Route', 1)[1].split('set_option', 1)[0]
        rows = re.findall(r'⟨\((\d+),\s*(\d+)\),(\d+),(\[[^]]+\])⟩', src)
        check(len(rows) == length == src.count('⟨'))
        m, high, edits = INITIAL.copy(), len(INITIAL), 0
        for code, signs, centre, patch in rows:
            moves = literal_eval(patch)
            check(0 < len(set(moves)) == len(moves) <= width)
            check(all(x < y and max(dist[int(centre)][x], dist[int(centre)][y]) <= radius
                      for x, y in moves))
            edits += len(moves)
            m.symmetric_difference_update(moves)
            check(nx.is_matching(g, m) and record(m) == int(code))
            check(len(m)+credit >= high and (name != 'strict' or len(m) > high))
            high = max(high, len(m))
            q = int(signs)
            check(0 <= q < 2**38 and (q ^ init) & pins == 0)
            check(all(edge(x, y) in m or (q >> x ^ q >> y) & 1 for x, y in g.edges))
        check(len(m) == 19 and len(m ^ INITIAL) == 21)
        finish.add((frozenset(m), q))
        print(name, length, 'steps,', edits, 'edits')
    check(len(finish) == 1)


class Sheet(Law):
    def __init__(self, terms, name):
        super().__init__(terms, name)
        self.edges = RIM if name == 'cover' else LOCAL
        v = dict(zip(self.edges, range(2, 2+len(self.edges)), strict=True))
        if name == 'cover':
            # Any transversal of the odd faces using <=6 edges is forced.
            hit = [self.any(v[e] for e in sorted(c)) for c in CYCLES]
            high = [1] + [-1]*7
            for b in v.values():
                for j in range(7, 0, -1):
                    high[j] = self.any([high[j], self.both(high[j-1], b)])
            self.finish([*hit, -high[-1], self.any(-v[e] for e in sorted(INITIAL))])
        else:
            distinct = [-self.both(v[e], v[f]) for e, f in combinations(v, 2)
                        if set(e).intersection(f)]
            match = -self.any(-b for b in distinct)
            paired = [self.any(v[e] for e in v if x in e) for x in sorted(BOTH)]
            self.finish([match, *paired, *[v[e] for e in sorted(KEEP)]])

    def expected(self, mask):
        m = {e for i, e in enumerate(self.edges) if mask >> i & 1}
        if self.n == 'cover':
            return [*(bool(m & c) for c in CYCLES), len(m) <= 6, bool(INITIAL - m)]
        vertices = [x for e in m for x in e]
        return [len(vertices) == len(set(vertices)), *(x in vertices for x in sorted(BOTH)),
                *(e in m for e in sorted(KEEP))]


def inspect(blob, cases):
    tours()
    end = 24 + 32*unpack_from('<Q', blob, 16)[0]
    root = unpack_from('<QQQ', blob, end)[2]
    definitions = list(iter_unpack('<4Q', blob[24+32*22:end]))

    def tree(t):
        k = (len(t)+1)//2
        return t[0] if len(t) == 1 else (tree(t[:k]), tree(t[k:]))

    rng = Random(783)
    start = sum(1 << RIM.index(e) for e in INITIAL)
    points = [start, *(start ^ (1 << i) for i in range(len(RIM)))]
    points.extend(i | (rng.getrandbits(38) << 9) for i in range(512))
    for mask in points:
        bits = [mask >> i & 1 for i in range(56)]
        val = {0: tree(bits[:28]), 1: tree(bits[28:]), 8: 1}
        for z, op, i, j in definitions:
            if op in (5, 6):
                check(i == j)
                val[z] = val[i][op-5]
            elif op == 2:
                check(i == j)
                val[z] = 1-val[i]
            else:
                check(op == 3)
                val[z] = val[i] & val[j]
        for c in cases:
            check(c.expected(mask) == [val[c.sym(t)] for t in c.constraints])
        check(val[root] == 1)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    for name in ('micromath', 'curriculum', 'dk', 'output'):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    prove_laws(args.micromath, args.curriculum, args.dk, args.output, 7,
               lambda terms: [Sheet(terms, 'cover'), Sheet(terms, 'release')], inspect,
               lambda cs: cs[0].sym(cs[0].constraints[-1]))
