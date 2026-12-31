"""Four local sign laws for two disjoint opening targets on a pentagon."""

from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from strand_laws import broken_join


class Signs(Law):
    """Trit coordinates are indicators of 1 and -1. Quarter turns use binary."""

    def trit(self, k):
        a, b = 2+2*k, 3+2*k
        return self.both(a, -b), self.both(b, -a)

    def equal(self, a, b):
        return -self.any(self.xor(x, y) for x, y in zip(a, b, strict=True))

    def third(self, a, b):
        p = [-self.any(a), *a]
        q = [-self.any(b), *b]

        def at(t):
            return self.any(self.both(u, q[(t-j) % 3]) for j, u in enumerate(p))

        return at(1), at(2)

    def digit(self, a):
        return self.any(a), a[1]

    def quarter(self, x, y):
        a, b = x
        c, d = y
        return self.xor(a, c), self.xor(self.xor(b, d), self.both(a, c))

    def __init__(self, terms, name):
        super().__init__(terms, name)
        x, y, z, t, u = (self.trit(k) for k in range(5))
        if name == "incidence":
            balanced = -self.any(self.third(self.third(x, y), z))
            star = [self.equal(a, t) for a in (x, y, z)]
            count = self.xor(self.xor(*star[:2]), star[2])
            active = -self.equal(x, y)
            repeated = self.both(-active, star[0])
            self.wires = [*star, count, active, repeated]
            self.finish([balanced, self.xor(count, self.xor(active, repeated))])
        elif name == "switch":
            a, b = self.any(x), self.any(y)
            same = self.equal(x, y)
            kept = self.any([-a, -b, same])
            c = self.third(x, y)
            cost = self.both(a, b)
            ink = self.digit(c)
            expected = self.quarter(self.quarter(self.digit(x), (-1, cost)),
                                    tuple(self.both(-a, bit) for bit in self.digit(y)))
            self.wires = [a, b, same, *c, cost, *ink, *expected]
            self.finish([kept, self.any([-self.equal(ink, expected),
                                         self.xor(self.any(c), self.any([a, b]))])])
        elif name == "tips":
            phase = self.quarter(self.quarter(self.digit(x), self.digit(y)), (-1, 6))
            meet = self.both(self.equal(x, y), self.any(x))
            self.wires = [*phase, meet]
            self.finish([-self.any(phase), self.xor(6, meet)])
        elif name == "contacts":
            total = self.third(self.third(self.third(x, y), self.third(z, t)), u)
            same, other = self.equal(x, y), self.equal(z, t)
            full = -self.any(-self.any(v) for v in (x, y, z, t, u))
            self.wires = [*total, same, other]
            self.finish([full, -self.any(total), -self.any([same, other])])
            self.broken = terms.neg(terms.conjoin([self.sym(v) for v in
                                                   (full, -self.any(total), -same)]))
        else:
            raise ValueError(name)


def direct(w, n):
    def item(j):
        return (((w >> (2*j)) & 1) - ((w >> (2*j+1)) & 1)) % 3

    def phase(i):
        return (0, 1, -1)[i]

    def bits(i):
        return [i & 1, (i >> 1) & 1]

    x, y, z, t, u = [item(k) for k in range(5)]
    if n == 0:
        counts = [v == t for v in (x, y, z)]
        pair = sum(counts) % 2
        active, repeated = x != y, x == y == t
        return [(x+y+z) % 3 == 0, pair != active + repeated], [*counts, pair, active, repeated]
    if n == 1:
        c = (x+y) % 3
        cost = x*y != 0
        expected = (phase(x)+2*cost+(phase(y) if x == 0 else 0)) % 4
        return [not cost or x == y, phase(c) % 4 != expected or
                (c == 0) != (x == y == 0)], [x != 0, y != 0, x == y, c == 1, c == 2,
                                               cost, *bits(phase(c)), *bits(expected)]
    if n == 2:
        odd = (w >> 4) & 1
        total = (phase(x)+phase(y)+2*odd) % 4
        hit = x == y != 0
        return [total == 0, odd != hit], [*bits(total), hit]
    total = (x+y+z+t+u) % 3
    return [all((x, y, z, t, u)), total == 0, x != y and z != t], [
        total == 1, total == 2, x == y, z == t]


def readback(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    require(len(cases) == 4, "number of assertions")

    def gates(t, row):
        if len(row) == 1:
            require(t == row[0], "guard")
        else:
            x, y = parts(t)
            m = (len(row)+1)//2
            gates(x, row[:m])
            gates(y, row[m:])

    for n, case in enumerate(cases):
        expected = [direct(w, n) for w in range(1024)]
        for k, row in enumerate([case.constraints, case.wires]):
            targets = zip(*(e[k] for e in expected), strict=True)
            for x, column in zip(row, targets, strict=True):
                value = read(case.symbols[abs(x)]) ^ (full if x < 0 else 0)
                require(value == sum(int(b) << t for t, b in enumerate(column)), "wire")
        gates(neg(case.goal), list(map(case.sym, case.constraints)))
        require(read(case.goal) == full, "law")
    expect = 0
    for w in range(1024):
        (proper, zero, _), fields = direct(w, 3)
        if not (proper and zero and not fields[2]):
            expect |= 1 << w
    require(read(cases[3].broken) == expect != full, "one prescribed pair can disagree")


def main(um, bridge, dk, folder):
    def laws(t):
        return [Signs(t, label) for label in ("incidence", "switch", "tips", "contacts")]

    prove_laws(um, bridge, dk, folder, 4, laws, readback, lambda c: c[3].broken)
    measure(um, folder)
    broken_join(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for argument in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(argument, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
