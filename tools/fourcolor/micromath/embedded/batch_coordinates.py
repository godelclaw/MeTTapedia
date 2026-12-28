"""Binary coordinates for Kempe rounds with a prescribed next cut."""

from argparse import ArgumentParser
from pathlib import Path

from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from rim_floor import Rim


class Pair(Rim):
    def equal(self, x, y):
        return self.all_of([-self.xor(i, j) for i, j in zip(x, y, strict=True)])

    def project(self, d, x):
        return self.both(self.any(x), -self.equal(d, x))

    def advance(self, x, d, e, s):
        change = self.xor(self.project(e, x), s)
        return [self.xor(i, self.both(j, change)) for i, j in zip(x, d, strict=True)]


class Transfer(Pair):
    """The next cut must separate exactly the edges missed by the first,
    in the sense that it must separate all of them and may separate others.
    """

    def __init__(self, terms):
        super().__init__(terms, "advance")
        x, y, d, e, s, t = [2, 3], [4, 5], [6, 7], [8, 9], 10, 11
        basic = self.all_of([self.any(d), self.any(e), -self.equal(x, y)])
        legal = self.both(basic, -self.equal(d, e))
        a, b = self.advance(x, d, e, s), self.advance(y, d, e, t)
        old = self.xor(self.project(d, x), self.project(d, y))
        covered = self.any([old, self.xor(s, t)])
        bad = self.any([self.xor(self.project(e, a), s),
                        self.xor(self.project(e, b), t),
                        self.xor(self.project(d, a), self.project(d, x)),
                        self.xor(self.project(d, b), self.project(d, y)),
                        self.xor(-self.equal(a, b), covered)])
        self.control = terms.neg(self.sym(self.both(basic, bad)))
        self.finish([legal, bad])


class Merge(Pair):
    """Reapplying the same direction erases the intermediate choice."""

    def __init__(self, terms):
        super().__init__(terms, "retarget")
        x, d, e, s, t = [2, 3], [6, 7], [8, 9], 10, 11
        basic = self.both(self.any(d), self.any(e))
        legal = self.both(basic, -self.equal(d, e))
        a = self.advance(x, d, e, s)
        b = self.advance(a, d, e, t)
        bad = -self.equal(b, self.advance(x, d, e, t))
        self.control = terms.neg(self.sym(self.both(basic, bad)))
        self.finish([legal, bad])


def obligations(code):
    x, y, d, e = [(code >> shift) & 3 for shift in (0, 2, 4, 6)]
    s, t = (code >> 8) & 1, code >> 9

    def bit(axis, colour):
        return colour not in (0, axis)

    def advance(colour, want):
        return colour if bit(e, colour) == want else colour ^ d

    legal = d != 0 and e != 0 and d != e
    a, b = advance(x, s), advance(y, t)
    covered = bit(d, x) != bit(d, y) or s != t
    yield legal and x != y, (bit(e, a) != s or bit(e, b) != t or
                             bit(d, a) != bit(d, x) or bit(d, b) != bit(d, y) or
                             (a != b) != covered)
    yield legal, advance(a, t) != advance(x, t)


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    expected = [[0, 0] for _ in cases]
    for code in range(1 << 10):
        for row, pair in zip(expected, obligations(code), strict=True):
            for i, value in enumerate(pair):
                row[i] |= value << code
    for case, (legal, bad) in zip(cases, expected, strict=True):
        x, y = parts(neg(case.goal))
        require(read(x) == legal and read(y) == bad, case.n + " statement")
        require(read(case.goal) == full, case.n + " implication")
        require(read(case.control) != full, case.n + " omitted condition")


def main(um, bridge, dk, folder):
    def cases(terms):
        return [Transfer(terms), Merge(terms)]

    prove_laws(um, bridge, dk, folder, 4, cases, inspect, lambda laws: laws[1].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
