"""The local width argument at each edge of a triangle.

Four binary demands label each of the triangle's three vertices and
the opposite vertex across each edge. Normalise the first label to
zero. This leaves 20 freely varying bits. A missed test agrees across
the edge and separates the two opposite vertices.
"""

from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path
from struct import iter_unpack, unpack_from
import shutil

from circuit import AND, FALSE, LEFT, NOT, RIGHT, TRUE
from compose import link
from layer_laws import Law
from midpoint import prove_laws
from pentagon_laws import wrong_projection
from port_laws import measure
from readback import require
from reindex import PAIR, Reindex
from replay import rejected, verify


class Span(Law):
    def __init__(self, terms, number):
        super().__init__(terms, f"span{number}")

        def diff(u, v):
            return [self.xor(x, y) for x, y in zip(u, v, strict=True)]

        def many(bits, n):
            def meet(row):
                t = 1
                for bit in row:
                    t = self.both(t, bit)
                return t
            return self.any([meet(c) for c in combinations(bits, n)])

        b, c, d, e, f = [list(range(i, i+4)) for i in range(2, 22, 4)]
        if number == 0:
            x, y, z = b, c, d
        elif number == 1:
            x, y, z = c, b, e
        else:
            x, y, z = diff(b, c), b, diff(b, f)
        self.wires = [self.sym(i) for i in x+y+z+e+f]
        changes = [x, y, diff(x, y), z, diff(x, z)]
        lost = [self.both(-a, r) for a, r in zip(x, diff(y, z), strict=True)]
        self.forced = many(lost, 2)
        thresholds = [[many(row, k) for k in range(1, 5)] for row in changes]
        self.wider = self.any([self.both(t, -ref) for row in thresholds[1:]
                               for t, ref in zip(row, thresholds[0], strict=True)])
        self.two = [self.both(r[1], -r[2]) for r in thresholds]
        self.proper = [self.any([self.xor(r[0], r[1]), self.xor(r[0], r[2])])
                       for r in changes]
        self.failure = self.any([-t for t in self.two+self.proper])
        self.finish([self.forced, -self.wider, self.failure])
        if number == 0:
            # One exception instead of two admits a counterexample.
            self.broken = terms.neg(terms.conjoin(
                [self.sym(t) for t in (many(lost, 1), -self.wider, self.failure)]))


def columns(n):
    """Bit j in column i gives coordinate i of assignment j."""
    for i in range(n):
        k = 1 << i
        x = ((1 << k) - 1) << k
        for j in range(i+1, n):
            x |= x << (1 << j)
        yield x


def readback(raw, cases):
    # Evaluate the stock challenge on all assignments in parallel.
    end = 24 + 32*unpack_from("<Q", raw, 16)[0]
    goal = unpack_from("<QQQ", raw, end)[2]
    definitions = iter_unpack("<4Q", raw[24 + 32*22:end])
    bits = list(columns(20))
    full = (1 << (1 << 20)) - 1

    def tree(row):
        if len(row) == 1:
            return row[0]
        mid = (len(row)+1)//2
        return tree(row[:mid]), tree(row[mid:])

    val = {0: tree(bits[:10]), 1: tree(bits[10:]), TRUE: full, FALSE: 0}
    for t, op, i, j in definitions:
        if op in (LEFT, RIGHT):
            require(i == j, "projection")
            val[t] = val[i][op-LEFT]
        elif op == NOT:
            require(i == j, "negation")
            val[t] = val[i] ^ full
        elif op == AND:
            val[t] = val[i] & val[j]
        elif op == PAIR:
            val[t] = (val[i], val[j])
        else:
            require(op == FALSE, "unexpected operation")
            val[t] = 0

    def counts(row):
        # Disjoint assignment masks for each possible Hamming weight.
        out = [full]
        for x in row:
            out = [(a & ~x) | (b & x) for a, b in zip(out+[0], [0]+out, strict=True)]
        return out

    pts = [[0]*4] + [bits[i:i+4] for i in range(0, 20, 4)]

    def edge(i, j):
        return [a ^ b for a, b in zip(pts[i], pts[j], strict=True)]

    require(goal == cases[0].terms.conjoin([c.goal for c in cases]), "root")
    require(len({c.goal for c in cases}) == 3, "different edges")
    for case, (i, j, k, l) in zip(cases, [(0, 1, 2, 3), (0, 2, 1, 4), (1, 2, 0, 5)],
                                   strict=True):
        edges = [edge(i, j), edge(i, k), edge(j, k), edge(i, l), edge(j, l)]
        masks = counts([~a & b for a, b in zip(edges[0], edge(k, l), strict=True)])
        widths = list(map(counts, edges))
        wider = 0
        for other in widths[1:]:
            for n, mask in enumerate(widths[0]):
                wider |= mask & sum(other[n+1:])

        def get(x):
            return val[case.symbols[abs(x)]] ^ (full if x < 0 else 0)

        require(get(case.forced) == sum(masks[2:]), "exceptional demands")
        require(get(case.wider) == wider, "widest edge")
        require(list(map(get, case.two)) == [w[2] for w in widths], "width two")
        require(list(map(get, case.proper)) == [(a ^ b) | (a ^ c) for a, b, c, _ in edges],
                "relative colours")
        require(get(case.forced) & ~wider, "vacuous hypotheses")
        if case is cases[0]:
            require((val[case.broken] ^ full) == (masks[1] & ~wider), "weaker test")
        require(val[case.goal] == full and not val[case.bad], "failed saturation")
    require(val[goal] == full and val[cases[0].broken] != full, "lost negative control")


def main(um, bridge, dk, folder):
    direct, shared = folder / "direct", folder / "shared"
    cases = []
    transport = None

    def make(terms):
        nonlocal transport
        cases.extend(Span(terms, i) for i in range(3))
        c = cases[0]
        transport = Reindex(terms, ((c.goal, t.goal, t.wires) for t in cases[1:]))
        return cases

    prove_laws(um, bridge, dk, direct, 5, make, readback, lambda cs: cs[0].broken)
    shared.mkdir()
    for name in ("join", "challenge.umd", "all.umd"):
        shutil.copy2(direct / name, shared / name)
    c = cases[0]
    (shared / c.n).mkdir()
    shutil.copy2(direct / c.n / "proof.ump", shared / c.n / "proof.ump")
    root = c.terms.conjoin([t.goal for t in cases])
    require(c.terms.dump(root) == (shared / "challenge.umd").read_bytes(), "same target")
    steps = link(bridge, dk, shared, cases[:1], root, derived=transport)
    print(steps, "linking instructions", verify(um, shared, shared / "all.ump"))
    rejected(um, direct / "broken", shared / "all.ump")
    wrong_projection(um, shared, steps)
    for output in (direct, shared):
        measure(um, output)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for argument in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(argument, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
