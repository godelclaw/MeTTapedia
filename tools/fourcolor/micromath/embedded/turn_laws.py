"""One triangle of pentagons and its two opposite comparisons."""

from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from strand_laws import broken_join


class Cell(Law):
    """The three requested and the three shared corners alternate."""

    def corners(self, p, q):
        self.p, self.q = p, q
        self.options = [self.both(self.xor(p[r], p[r-1]), -self.xor(q[r], q[r-1]))
                        for r in range(3)]
        self.open = self.any(self.options)

    def works(self, colours):
        def clash(x, y):
            return self.both(-self.xor(x[0], y[0]), -self.xor(x[1], y[1]))

        bad = [clash(x, y) for x, y in combinations(colours, 2)]
        for r, x in enumerate(colours):
            bad.append(clash(x, (-1, self.p[r])))
            bad.extend(clash(x, (1, self.q[s])) for s in range(3) if r != s)
        return -self.any(bad)


class Trial(Cell):
    def __init__(self, terms):
        super().__init__(terms, "trial")
        # Exchanging colour names within each palette independently
        # makes the first corner of each palette zero.
        self.corners([-1, 2, 3], [-1, 4, 5])
        self.legal = self.works([(6, 7), (8, 9), (10, 11)])
        self.finish([self.legal, -self.open])


class Fill(Cell):
    def __init__(self, terms):
        super().__init__(terms, "fill")
        self.corners([2, 3, 4], [5, 6, 7])
        # Choose a working pair of opposite comparisons. Site r+1
        # uses the second palette exactly when option r was taken.
        x, y, _ = self.options
        take = [x, self.both(-x, y), self.both(-x, -y)]
        self.choice = [(take[r-1], -self.any([self.both(take[r-1], self.q[r-1]),
                                               self.both(-take[r-1], self.p[r])]))
                       for r in range(3)]
        self.legal = self.works(self.choice)
        self.finish([self.open, -self.legal])
        # Allow unequal shared corners as a deliberate false claim.
        self.broken = terms.neg(terms.conjoin([self.sym(self.any([
            self.xor(2, 3), self.xor(3, 4)])), self.sym(-self.legal)]))


class Supply(Cell):
    def __init__(self, terms):
        super().__init__(terms, "supply")
        self.corners([2, 3, 4], [5, 5, 5])
        self.mixed = self.both(self.any(self.p), self.any(-x for x in self.p))
        self.finish([self.xor(self.open, 6), -self.xor(self.mixed, 6)])


class Cancel(Law):
    """The six edge products isolate the difference opposite an equal pair."""

    def __init__(self, terms):
        super().__init__(terms, "cancel")
        x, y = [2, 3, 4], [5, 6, 7]
        perimeter = [self.both(x[j], y[k]) for j in range(3) for k in range(3) if j != k]
        parity = perimeter[0]
        for bit in perimeter[1:]:
            parity = self.xor(parity, bit)
        opposite = self.both(self.xor(x[0], x[1]), self.xor(y[1], y[2]))
        self.tested = [*perimeter, parity, opposite]
        self.finish([-self.xor(y[0], y[1]), self.xor(parity, opposite)])


def meaning(w, i):
    bits = [(w >> j) & 1 for j in range(10)]
    if i == 3:
        a, b, c, u, v, t = bits[:6]
        sides = [a*v, a*t, b*u, b*t, c*u, c*v]
        total = sum(sides) % 2
        test = (a ^ b) * (v ^ t)
        return [u == v, total != test], [*sides, total, test]
    p = [0, *bits[:2]] if i == 0 else bits[:3]
    q = [0, *bits[2:4]] if i == 0 else bits[3:6] if i == 1 else [bits[3]]*3
    pairs = [p[r] != p[r-1] and q[r] == q[r-1] for r in range(3)]
    opened = any(pairs)
    if i == 2:
        varied = len(set(p)) == 2
        return [opened != bits[4], varied == bits[4]], [*pairs, opened, varied]
    if i == 0:
        row = [tuple(bits[r:r+2]) for r in (4, 6, 8)]
    else:
        at = (pairs.index(True)+1) % 3 if opened else 0
        row = [(1, 1-q[r-1]) if r == at else (0, 1-p[r]) for r in range(3)]
    # Compare against every edge of the patch directly.
    rim = [(0, p[0]), (1, q[2]), (0, p[1]), (1, q[0]), (0, p[2]), (1, q[1])]
    legal = len(set(row)) == 3 and all(row[x] != rim[(2*x+j) % 6]
                                       for x in range(3) for j in (-1, 0, 1))
    guard = [legal, not opened] if i == 0 else [opened, not legal]
    return guard, [*pairs, opened, legal] + ([] if i == 0 else [b for x in row for b in x])


def readback(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    require(len(cases) == 4, "four clauses")
    for i, case in enumerate(cases):
        values = [meaning(w, i) for w in range(1024)]
        check = (case.tested if i == 3 else
                 [*case.options, case.open, case.mixed if i == 2 else case.legal])
        if i == 1:
            check.extend(b for x in case.choice for b in x)
        for group, wires in enumerate([case.constraints, check]):
            expected = zip(*(row[group] for row in values), strict=True)
            for w, bits in zip(wires, expected, strict=True):
                value = read(case.symbols[abs(w)]) ^ (full if w < 0 else 0)
                require(value == sum(int(b) << t for t, b in enumerate(bits)),
                        "hexagon wire meaning")
        require(parts(neg(case.goal)) == tuple(map(case.sym, case.constraints)), "guards")
        require(read(case.goal) == full, "law")
    expect = sum(1 << w for w in range(1024) if (w & 7) in (0, 7)
                 or meaning(w, 1)[1][4])
    require(read(cases[1].broken) == expect != full, "omitting a shared comparison")


def main(um, bridge, dk, folder):
    prove_laws(um, bridge, dk, folder, 4, lambda t: [Trial(t), Fill(t), Supply(t), Cancel(t)],
               readback, lambda c: c[1].broken)
    measure(um, folder)
    broken_join(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for argument in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(argument, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
