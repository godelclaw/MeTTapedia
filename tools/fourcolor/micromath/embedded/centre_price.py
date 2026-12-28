"""A three-site price law for arbitrary rims and the shape of equality."""

from argparse import ArgumentParser
from pathlib import Path

from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from rim_floor import Rim


class Site(Rim):
    """Three flags of large vertices, then seven low-first bits of the bill."""

    def __init__(self, terms, tight):
        super().__init__(terms, "pricetie" if tight else "pricebound")
        left, large, right = 2, 3, 4
        units = [[(1 << i, i+5)] for i in range(7)]
        flank = self.any([left, right])
        pair = self.both(left, right)
        broad = self.all_of([
            -self.over(units, 75),
            self.any([large, -self.over(units, 0)]),
            self.any([-flank, -self.over(units, 60)]),
        ])
        legal = self.both(broad, self.any([-pair, -self.over(units, 50)]))
        # Double both sides. A large site has 150 available, a low site
        # has 50 next to a large site and 40 otherwise.
        rows = [[(2 << i, i+5)] for i in range(7)]
        rows += [[(25, left)], [(25, right)], [(100, -large)],
                 [(10, self.both(-large, -flank))]]
        excess = self.over(rows, 150)
        self.control = terms.neg(self.sym(self.both(broad, excess)))
        if tight:
            equality = self.both(self.over(rows, 149), -excess)
            forced = self.both(-self.xor(left, right), self.any([large, left]))
            self.finish([self.both(legal, equality), -forced])
        else:
            self.finish([legal, excess])


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    tables = [0] * 4
    for code in range(1024):
        left, large, right = [(code >> i) & 1 for i in range(3)]
        bill = code >> 3
        k = left + right
        limit = (75, 60, 50)[k] if large else 0
        price = 50 if large else (25 if k else 20)
        margin = 2*price + 50*large - 2*bill - 25*k
        for i, test in enumerate((bill <= limit, margin < 0,
                                  bill <= limit and margin == 0,
                                  k == 1 or (not large and not k))):
            tables[i] |= test << code
    for i, law in enumerate(cases):
        a, b = parts(neg(law.goal))
        require([read(a), read(b)] == tables[2*i:2*i+2], law.n + " operands")
        require(read(law.goal) == full, law.n)
    require(not (read(cases[0].control) >> (7+51*8) & 1), "two flanks, bill 51")


def main(um, bridge, dk, folder):
    def cases(terms):
        return [Site(terms, False), Site(terms, True)]

    prove_laws(um, bridge, dk, folder, 4, cases, inspect, lambda laws: laws[0].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
