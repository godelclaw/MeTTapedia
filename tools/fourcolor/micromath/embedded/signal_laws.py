"""Finite Boolean laws for the mod-two triangle test and a shared clearing choice."""

from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from ribbon_laws import Palette, SITES
from strand_laws import broken_join


class Corner(Palette):
    """The indicator of each available name sums to one on a triangle."""

    def __init__(self, terms):
        super().__init__(terms, "corner")
        a, b, c, k, t = SITES
        hits = [self.equal(z, t) for z in (a, b, c)]
        self.finish([self.apart(a, b, c, k), self.apart(b, c, k), self.apart(c, k),
                     self.apart(t, k), -self.xor(self.xor(*hits[:2]), hits[2])])


class Boundary(Law):
    """Choose one of four sites, then evaluate its corrected value over F2."""

    def __init__(self, terms):
        super().__init__(terms, "boundary")
        x, y, u, a, b, v = range(2, 8)
        f, g, h, i = (self.both(-x, -y), self.both(x, -y),
                      self.both(-x, y), self.both(x, y))

        def at(values):
            return self.any(self.both(flag, bit)
                            for flag, bit in zip((f, g, h, i), values, strict=True))

        end = self.xor(a, b)
        base = at([end, a, b, end])
        left = self.both(self.xor(self.any([f, h]), h), self.xor(u, end))
        right = self.both(self.xor(self.any([g, i]), g), self.xor(v, end))
        partial = self.xor(base, left)
        goal = at([u, a, b, v])
        self.trace = [self.sym(k) for k in (base, left, right, goal)]
        self.finish([-self.xor(8, self.xor(partial, right)), self.xor(8, goal)])
        self.broken = terms.neg(self.sym(self.xor(partial, goal)))


class Clear(Law):
    """Two sets of requirements in one component must share a decision."""

    def __init__(self, terms):
        super().__init__(terms, "clear")
        m, n, p, q = range(2, 6)
        feasible = self.any([self.both(-m, -n), self.both(-p, -q)])
        conflict = self.any(self.both(x, y) for x in (m, n) for y in (p, q))
        self.finish([-self.xor(6, feasible), -self.xor(6, conflict)])
        alone = self.any([self.both(m, p), self.both(n, q)])
        self.broken = self.sym(self.xor(feasible, alone))


def values(word):
    a, b, c, k, t = [(word >> (2*i)) & 3 for i in range(5)]
    x, y, left, right = [bool(word >> i & 1) for i in range(4)]
    free = any((flip or not (x or y)) and (not flip or not (left or right))
               for flip in (False, True))
    return [[a not in (b, c, k), b not in (c, k), c != k, t != k,
             (a, b, c).count(t) % 2 == 0],
            [(word >> 6 & 1) == (word >> (2+a) & 1),
             (word >> 6 & 1) != (word >> (2+a) & 1)],
            [(word >> 4 & 1) == free, (word >> 4 & 1) == ((x or y) and (left or right))]]


def trace(word):
    u, a, b, v = [word >> i & 1 for i in range(2, 6)]
    i = word & 3
    return ((a ^ b, a, b, a ^ b)[i], (u ^ a ^ b) if i == 0 else 0,
            (v ^ a ^ b) if i == 3 else 0, (u, a, b, v)[i])


def readback(raw, cases):
    read, neg, _, full = decode(raw, cases)
    for i, case in enumerate(cases):
        inputs = [case.sym(x) for x in case.constraints]
        for j, t in enumerate(inputs):
            expect = sum(1 << m for m in range(1024) if values(m)[i][j])
            require(read(t) == expect, "colour or bit semantics")
        require(case.terms.conjoin(inputs) == neg(case.goal), "serialized constraints")
        require(read(case.goal) == full, "law")
    for j, t in enumerate(cases[1].trace):
        expect = sum(1 << m for m in range(1024) if trace(m)[j])
        require(read(t) == expect, "central value, endpoint corrections and desired value")
    require(read(cases[1].broken) != full, "right endpoint needs a correction")
    require(read(cases[2].broken) != full, "one component cannot make two choices")


def main(um, bridge, dk, folder):
    prove_laws(um, bridge, dk, folder, 4,
               lambda t: [Corner(t), Boundary(t), Clear(t)], readback, lambda c: c[2].broken)
    measure(um, folder)
    broken_join(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for argument in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(argument, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
