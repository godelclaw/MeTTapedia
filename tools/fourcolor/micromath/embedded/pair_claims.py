"""Check the local bounds for disjoint pentagon pairs on a rim."""

from argparse import ArgumentParser
from pathlib import Path

from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from rim_floor import Rim


class Disjoint(Rim):
    """Two incident edges and a private claim use one pentagon slot."""

    def __init__(self, terms):
        super().__init__(terms, "disjoint")
        left, right, private, five = range(2, 6)
        pair = self.any([left, right])
        row = [left, right, private, -five]
        free = self.all_of([self.any([-pair, five]), self.any([-private, five]),
                            -self.both(pair, private)])
        legal = self.both(free, -self.both(left, right))
        bad = self.at_least(row, 2)
        self.control = terms.neg(self.sym(self.both(free, bad)))
        self.tight = terms.neg(self.sym(self.both(legal, self.any(row))))
        self.finish([legal, bad])


class Cover(Rim):
    """If the first slot is trimmed away, one edge must pay for it."""

    def __init__(self, terms):
        super().__init__(terms, "cover")
        left, right, first, third = range(2, 6)
        keep = self.both(first, -third)
        legal = self.any([-first, -third, left, right])
        row = [first, -keep, -left, -right]
        bad = self.all_of(row)
        self.control = terms.neg(self.sym(bad))
        self.tight = terms.neg(self.sym(self.both(legal, self.at_least(row, 3))))
        self.finish([legal, bad])


class Pack(Rim):
    """Reserve two consecutive slots per mark."""

    def __init__(self, terms):
        super().__init__(terms, "pack")
        first, third, m, n = range(2, 6)
        clear = -self.both(self.any([m, n]), self.any([first, third]))
        legal = self.both(clear, -self.both(m, n))
        row = [third, self.both(first, -third), m, n]
        bad = self.at_least(row, 2)
        self.control = terms.neg(self.sym(self.both(clear, bad)))
        self.tight = terms.neg(self.sym(self.both(legal, self.any(row))))
        self.finish([legal, bad])


def obligations(code):
    a, b, c, d = [(code >> i) & 1 for i in range(4)]
    yield (max(a, b, c) <= d and a+b <= 1 and (a+b)*c == 0), a+b+c > d
    yield c*d <= a+b, c > c*(1-d)+a+b
    yield (c+d <= 1 and (c+d)*(a+b) == 0), b+a*(1-b)+c+d > 1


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
        require(read(case.goal) == full, "pair implication")
        require(read(case.control) != full, case.n + " missing hypothesis")
        require(read(case.tight) != full, case.n + " tight bound")


def main(um, bridge, dk, folder):
    def cases(terms):
        return [Disjoint(terms), Cover(terms), Pack(terms)]

    prove_laws(um, bridge, dk, folder, 4, cases, inspect, lambda laws: laws[0].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
