"""Sharp width for unrestricted moves. Finite laws of the six squares.

Four port signs and two internal signs suffice for a tile. Eight shared
corner signs suffice for the cube. Read the incidence from the Lean
definition, then check against the labelled dodecahedron.
"""

from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path
import re

import networkx as nx

from augment import check, edge
from layer_laws import Law, inspect
from midpoint import prove_laws
from replay import rejected


def cube():
    source = (Path(__file__).resolve().parents[4] /
              'lean/fourcolor-classical/MettapediaFourColor/LocalCubeTile.lean').read_text()
    raw = source.split('def tiles : List Tile :=', 1)[1].split('def corners', 1)[0]
    tiles = [tuple(map(int, row.split(','))) for row in re.findall(r'⟨([0-9, ]+)⟩', raw)]
    cables = [edge(i, j) for a, b, c, d, x, y in tiles
              for i, j in [(a, x), (b, x), (c, y), (d, y), (x, y)]]
    check(len(cables) == 30 and set(cables) == {edge(i, j) for i, j in nx.dodecahedral_graph().edges})
    corners = sorted({i for row in tiles for i in row[:4]})
    check(len(corners) == 8 and len({i for row in tiles for i in row[4:]} - set(corners)) == 12)
    return [tuple(map(corners.index, row[:4])) for row in tiles]


class Cost(Law):
    def at_least(self, bits, n):
        q = [1] + [-1]*n
        for t in bits:
            for i in range(n, 0, -1):
                q[i] = self.any([q[i], self.both(t, q[i-1])])
        return q[n]

    def __init__(self, terms, name, squares):
        super().__init__(terms, name)
        self.squares = squares
        a, b, c, d, x, y = range(2, 8)
        xor, both, some = self.xor, self.both, self.any
        if name == 'tip':
            # a,b corner signs, c tip sign. d middle edge, x,y other edges.
            split = xor(a, b)
            legal = [-both(t, u) for t, u in combinations((d, x, y), 2)]
            lost = both(some([x, y]), -d)
            self.finish([some([xor(a, c), x]), some([xor(b, c), y]), *legal,
                         some([both(split, -lost), both(-split, -xor(a, c))])])
        elif name == 'tile':
            same = [-xor(i, j) for i, j in [(a, x), (b, x), (c, y), (d, y), (x, y)]]
            ab, cd = xor(a, b), xor(c, d)
            low = [ab, cd, -some([ab, cd, xor(a, c)])]
            self.finish([some(low), some(both(self.at_least(low, k), -self.at_least(same, k))
                                         for k in (1, 2))])
        else:
            corners = list(range(2, 10))
            marks = []
            for row in squares:
                a, b, c, d = (corners[i] for i in row)
                ab, cd = xor(a, b), xor(c, d)
                marks.extend((ab, cd, some([ab, cd]) if name == 'edits'
                              else -some([ab, cd, xor(a, c)])))
            self.finish([some(xor(corners[0], t) for t in corners[1:]), -self.at_least(marks, 6)])

    def inspect(self, val, bits):
        a, b, c, d, x, y = bits[:6]
        if self.n == 'tip':
            return [a != c or x, b != c or y, d+x <= 1, d+y <= 1, x+y <= 1,
                    not (x+y > 0 and not d) if a != b else a == c]

        def price(row):
            a, b, c, d = row
            return min((a == i)+(b == i)+(c == j)+(d == j)+(i == j)
                       for i in (0, 1) for j in (0, 1))

        if self.n == 'tile':
            return [price(bits[:4]) > 0, (a == x)+(b == x)+(c == y)+(d == y)+(x == y) < price(bits[:4])]
        rows = [tuple(bits[i] for i in r) for r in self.squares]
        if self.n == 'edits':
            demands = [(a != b)+(c != d) for a, b, c, d in rows]
            return [len(set(bits[:8])) > 1, sum(demands)+sum(k > 0 for k in demands) < 6]
        return [len(set(bits[:8])) > 1, sum(map(price, rows)) < 6]


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    for argument in ('micromath', 'curriculum', 'dk', 'output'):
        parser.add_argument(argument, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    squares = cube()

    def cases(terms):
        return [Cost(terms, name, squares) for name in ('tip', 'tile', 'edits', 'peak')]

    def controls(proofs):
        # Remove the nonconstant hypothesis. The constant assignment defeats it.
        p = proofs[2]
        bad = args.output / 'all-corners'
        bad.mkdir()
        (bad / 'challenge.umd').write_bytes(p.terms.dump(p.terms.neg(p.sym(p.constraints[-1]))))
        rejected(args.micromath, bad, args.output / 'edits/proof.ump')
        return p.sym(p.constraints[0])

    prove_laws(args.micromath, args.curriculum, args.dk, args.output, 4, cases, inspect, controls)
