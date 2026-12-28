"""Check the directed charge on three successive rim positions."""

from argparse import ArgumentParser
from pathlib import Path

from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from rim_floor import Rim


class Window(Rim):
    """The last two bits describe sharing and incidence at the middle site."""

    def __init__(self, terms):
        super().__init__(terms, "window")
        x, y, i, j, m, l, r, shared, hinge, direct = range(2, 12)
        private = self.both(m, -shared)
        left = self.both(l, m)
        right = self.both(r, y)
        double = self.both(self.any([x, i, j]), y)
        simple = self.all_of([
            -self.at_least([x, i, j], 2),
            -self.both(l, self.any([x, i])),
            -self.both(j, m),
            -self.both(l, private),
            self.any([-y, direct]),
            self.any([-self.all_of([-m, -r, direct, shared]), hinge]),
        ])
        guard = self.any([-double, r, shared])
        domain = self.both(simple, guard)
        bill = [x, y, i, j, private, left, -m, -hinge, -right]
        bad = self.at_least(bill, 5)
        self.control = terms.neg(self.sym(self.both(simple, bad)))
        self.tight = terms.neg(self.sym(self.both(domain, self.at_least(bill, 4))))
        self.finish([domain, bad])


class Neighbours(Rim):
    """Every private pentagon can use a free hexagon on at least one side."""

    def __init__(self, terms):
        super().__init__(terms, "neighbours")
        p, x, y, left, right, big, tall = range(2, 9)
        common = -self.both(p, self.any([big, tall, left, right]))
        guard = -self.all_of([p, x, y])
        domain = self.both(common, guard)
        a = self.any([big, x, left])
        b = self.any([tall, y, right])
        bad = self.all_of([p, a, b])
        self.control = terms.neg(self.sym(self.both(common, bad)))
        self.tight = terms.neg(self.sym(self.both(domain, self.at_least([p, a, b], 2))))
        self.finish([domain, bad])


def obligations(code):
    bits = [(code >> i) & 1 for i in range(10)]
    x, y, i, j, m, l, r, shared, hinge, direct = bits
    private = m and not shared
    valid = (x+i+j <= 1 and not (l and (x or i)) and not (j and m)
             and not (l and private) and y <= direct
             and (m or r or not direct or not shared or hinge)
             and (x+y+i+j <= 1 or r or shared))
    yield bool(valid), x+y+i+j+private+l*m > 1+m+hinge+r*y
    p, x, y, left, right, big, tall = bits[:7]
    free = int(not (x or left or big)) + int(not (y or right or tall))
    yield not (p and (big or tall or left or right or (x and y))), p > free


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
        require(read(case.goal) == full, "rim implication")
        require(read(case.control) != full, case.n + " missing hypothesis")
        require(read(case.tight) != full, case.n + " tight bound")


def main(um, bridge, dk, folder):
    def cases(terms):
        return [Window(terms), Neighbours(terms)]

    prove_laws(um, bridge, dk, folder, 4, cases, inspect, lambda laws: laws[0].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
