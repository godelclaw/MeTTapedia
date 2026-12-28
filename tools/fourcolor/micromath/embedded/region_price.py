"""Price transfers for centres of degree five, six and at least seven."""

from argparse import ArgumentParser
from pathlib import Path

from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from rim_floor import Rim


class Transfer(Rim):
    """Use three large flags, then a seven-bit unsigned charge."""

    def __init__(self, terms, degree):
        super().__init__(terms, ("fiveprice", "sixprice", "strictprice")[degree-5])
        left, large, right = 2, 3, 4
        units = [[(1 << i, i+5)] for i in range(7)]
        flank = self.any([left, right])
        pair = self.both(left, right)
        broad = self.all_of([
            -self.over(units, 74 if degree == 6 else 75),
            self.any([large, -self.over(units, 0)]),
            self.any([-flank, -self.over(units, 60)]) if degree == 7 else 1,
        ])
        legal = self.both(broad, self.any([-pair, -self.over(units, 60 if degree == 5 else 49)]))
        if degree == 7:
            # At a low site with both flanks large the clean case forces
            # price 30. Else use the lower bound 20 at low sites.
            rows = [[(2 << i, i+5)] for i in range(7)]
            rows += [[(26, left)], [(26, right)], [(92, -large)],
                     [(20, self.both(-large, -pair))]]
            excess = self.over(rows, 150)
        else:
            rate, bonus, bound = (15, 60, 90) if degree == 5 else (25, 49, 99)
            rows = units + [[(rate, left)], [(rate, right)], [(bonus, -large)]]
            excess = self.over(rows, bound)
        self.control = terms.neg(self.sym(self.both(broad, excess)))
        self.finish([legal, excess])


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    tables = [0] * 6
    for code in range(1024):
        left, large, right = [(code >> i) & 1 for i in range(3)]
        bill = code >> 3
        k = left + right
        price = 50 if large else (30 if k == 2 else 20)
        limits = [(75, 75, 60), (74, 74, 49), (75, 60, 49)]
        margins = [30 + 60*large - bill - 15*k,
                   50 + 49*large - bill - 25*k,
                   2*price + 52*large - 2*bill - 26*k - 2]
        for i, row in enumerate(limits):
            tables[2*i] |= (bill <= large*row[k]) << code
            tables[2*i+1] |= (margins[i] < 0) << code
    for i, law in enumerate(cases):
        a, b = parts(neg(law.goal))
        require([read(a), read(b)] == tables[2*i:2*i+2], law.n + " operands")
        require(read(law.goal) == full, law.n)
    require(not (read(cases[2].control) >> (7+50*8) & 1), "two flanks, bill 50")


def main(um, bridge, dk, folder):
    def cases(terms):
        return [Transfer(terms, d) for d in (5, 6, 7)]

    prove_laws(um, bridge, dk, folder, 4, cases, inspect, lambda laws: laws[2].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
