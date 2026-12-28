"""Bound the load on one selected vertex with at most two exclusive neighbours."""

from argparse import ArgumentParser
from pathlib import Path

from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from rim_floor import Rim


class Load(Rim):
    """Seven bits give the weight, three give the bound on large neighbours."""

    def __init__(self, terms, p):
        super().__init__(terms, ("none", "one", "two")[p])

        def le(n):
            if n < 0:
                return -1
            if n >= 127:
                return 1
            test = 1
            for i in range(7):
                bit = 2+i
                test = self.any([-bit, test]) if n >> i & 1 else self.both(-bit, test)
            return test

        def degree(d):
            return self.all_of(bit if (d >> i) & 1 else -bit
                               for i, bit in enumerate((9, 10, 11)))

        ds = range(p, 5)
        limits = (75, 75, 60 if p == 2 else 75, 50, 35)
        legal = self.any(self.both(degree(d), le(limits[d])) for d in ds)

        def covered(extra):
            # Below 75 the private neighbours cost at most twice the
            # centre weight. At 75 every neighbour weighs at most 74.
            at75 = self.both(le(75), -le(74))
            return self.any(self.both(degree(d), self.any([
                le(min(74, (375-75*(d-p)) // (2+2*p))),
                at75 if 150+74*(d+p)+extra <= 375 else -1])) for d in ds)

        if p == 1:
            self.control = terms.neg(self.sym(self.both(legal, -covered(4))))
        self.finish([legal, -covered(3)])


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    for p, law in enumerate(cases):
        premise = conclusion = 0
        for code in range(1024):
            u, d = code & 127, code >> 7
            ok = p <= d <= 4 and u <= 75 and (d != 3 or u <= 50)
            ok = ok and (d != 4 or u <= 35) and (d != 2 or p != 2 or u <= 60)
            side = min(75, 149-u)
            bound = 2*u + 2*p*min(u, side) + (d-p)*side + 3*(u == 75)
            within = p <= d <= 4 and u <= 75 and bound <= 375
            premise |= ok << code
            conclusion |= (not within) << code
        a, b = parts(neg(law.goal))
        require((read(a), read(b)) == (premise, conclusion), law.n + " operands")
        require(read(law.goal) == full, law.n)
    require(not (read(cases[1].control) >> (75+2*128) & 1), "four units fail")


def main(um, bridge, dk, folder):
    def cases(terms):
        return [Load(terms, p) for p in range(3)]

    prove_laws(um, bridge, dk, folder, 4, cases, inspect, lambda laws: laws[1].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
