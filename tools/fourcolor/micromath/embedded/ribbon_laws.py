"""Finite colour laws for two-switch repair at an open pentagon."""

from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from strand_laws import broken_join


class Palette(Law):
    def equal(self, a, b):
        return -self.any(self.xor(x, y) for x, y in zip(a, b, strict=True))

    def apart(self, a, *others):
        return -self.any(self.equal(a, b) for b in others)


SITES = [(i, i+1) for i in range(2, 12, 2)]


class Triangle(Palette):
    """Two proper colourings agree on a base, and neither tip has colour k."""

    def __init__(self, terms):
        super().__init__(terms, "determine")
        a, b, c, d, k = SITES
        self.finish([self.apart(a, b, k), self.apart(b, k), self.apart(c, a, b, k),
                     self.apart(d, a, b, k), -self.equal(c, d)])
        relaxed = self.constraints[:3] + [self.apart(d, a, b), self.constraints[-1]]
        self.broken = terms.neg(terms.conjoin([self.sym(t) for t in relaxed]))


class Turn(Palette):
    """From k,a,b,c,a change one end to obtain k,t,b,c,a or k,a,b,c,s."""

    def __init__(self, terms):
        super().__init__(terms, "opposite")
        a, b, c, t, s = SITES
        self.finish([self.apart(a, b, c), self.apart(b, c), self.equal(t, c), self.equal(s, b),
                     self.any((self.equal(a, t), self.equal(a, s)))])


class Missing(Palette):
    """At the first site a free alternative has been named zero."""

    def __init__(self, terms):
        super().__init__(terms, "missing")
        a, b, c, d, e = SITES
        zero = [-self.any(x) for x in SITES]
        self.finish([self.any(zero), -zero[0], -zero[1], -zero[4], self.apart(c, d),
                     -self.xor(zero[2], zero[3])])


def values(m):
    a, b, c, d, e = [(m >> (2*i)) & 3 for i in range(5)]
    return [[a not in (b, e), b != e, c not in (a, b, e), d not in (a, b, e), c != d],
            [a not in (b, c), b != c, d == c, e == b, a in (d, e)],
            [0 in (a, b, c, d, e), a != 0, b != 0, e != 0, c != d, (c == 0) == (d == 0)]]


def readback(raw, cases):
    read, neg, _, full = decode(raw, cases)
    for i, case in enumerate(cases):
        inputs = [case.sym(x) for x in case.constraints]
        for j, t in enumerate(inputs):
            expect = sum(1 << m for m in range(1024) if values(m)[i][j])
            require(read(t) == expect, "colour semantics")
        require(case.terms.conjoin(inputs) == neg(case.goal), "serialized constraints")
        require(read(case.goal) == full, "law")
    require(read(cases[0].broken) != full, "fourth colour can break the link")


def main(um, bridge, dk, folder):
    prove_laws(um, bridge, dk, folder, 4,
               lambda t: [Triangle(t), Turn(t), Missing(t)], readback, lambda c: c[0].broken)
    measure(um, folder)
    broken_join(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for argument in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(argument, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
