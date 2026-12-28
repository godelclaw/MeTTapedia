"""Check payments at the ends of arbitrarily long runs on a rim."""

from argparse import ArgumentParser
from pathlib import Path

from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from rim_floor import Rim


class Shift(Rim):
    """Count an end in the middle against a selection on the left."""

    def __init__(self, terms):
        super().__init__(terms, "shift")
        left, middle, right, end = range(2, 6)
        pair = self.both(left, right)
        keep = self.both(left, -right)
        sub = self.any([-end, middle])
        force = self.any([-pair, self.both(middle, -end)])
        legal = self.both(sub, force)
        row = [left, end, -keep, -middle]
        bad = self.at_least(row, 3)
        self.control = terms.neg(self.sym(self.both(sub, bad)))
        self.tight = terms.neg(self.sym(self.both(legal, self.at_least(row, 2))))
        self.finish([legal, bad])


class Window(Rim):
    """Three possible ends and the last two marks cost at most two."""

    def __init__(self, terms):
        super().__init__(terms, "window")
        a, b, c, u, v = range(2, 7)
        free = self.all_of([-self.both(u, self.any([a, b, v])),
                            -self.both(v, self.any([b, c]))])
        legal = self.both(free, -self.all_of([a, b, c]))
        row = [a, b, c, u, v]
        bad = self.at_least(row, 3)
        self.control = terms.neg(self.sym(self.both(free, bad)))
        self.tight = terms.neg(self.sym(self.both(legal, self.at_least(row, 2))))
        self.finish([legal, bad])


class Link(Rim):
    """Two large neighbours flanked by fives on a pentagonal link."""

    def __init__(self, terms):
        super().__init__(terms, "flanks")
        f = list(range(2, 7))
        high = list(range(7, 12))
        middle = [self.all_of([high[i], f[i-1], f[(i+1) % 5]]) for i in range(5)]
        common = [self.all_of([f[i], middle[i-1], middle[(i+1) % 5]]) for i in range(5)]
        disjoint = self.all_of(-self.both(x, y) for x, y in zip(f, high, strict=True))
        legal = self.both(disjoint, self.at_least(middle, 2))
        bad = self.any([-self.at_least(f, 3), -self.any(common), self.at_least(common, 2)])
        self.control = terms.neg(self.sym(self.both(disjoint, bad)))
        self.tight = terms.neg(self.sym(self.both(legal, self.at_least(f, 3))))
        self.finish([legal, bad])


def obligations(code):
    bits = [(code >> i) & 1 for i in range(10)]
    a, b, c, u, v = bits[:5]
    yield u <= b and (not (a*c) or b > u), a+u > a*(1-c)+b
    yield (a+b+c <= 2 and a*u+b*u+u*v+b*v+c*v == 0), a+b+c+u+v > 2
    f, high = bits[:5], bits[5:]
    mid = {i for i in range(5) if high[i] and f[i-1] and f[(i+1) % 5]}
    shared = sum(f[i] for i in range(5) if {(i-1) % 5, (i+1) % 5} <= mid)
    good = len(mid) >= 2 and all(x+y <= 1 for x, y in zip(f, high, strict=True))
    yield good, sum(f) < 3 or shared != 1


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    expected = [[0, 0] for _ in cases]
    for code in range(1 << 10):
        for row, pair in zip(expected, obligations(code), strict=True):
            for i, value in enumerate(pair):
                row[i] |= value << code
    for case, (a, b) in zip(cases, expected, strict=True):
        x, y = parts(neg(case.goal))
        require(read(x) == a, case.n + " hypothesis")
        require(read(y) == b, case.n + " over budget")
        require(read(case.goal) == full, "end implication")
        require(read(case.control) != full, case.n + " missing hypothesis")
        require(read(case.tight) != full, case.n + " tight bound")


def main(um, bridge, dk, folder):
    def cases(terms):
        return [Shift(terms), Window(terms), Link(terms)]

    prove_laws(um, bridge, dk, folder, 4, cases, inspect, lambda laws: laws[0].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
