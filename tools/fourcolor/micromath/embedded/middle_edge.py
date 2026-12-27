"""Boundary tests for two four-step paths with adjacent middle vertices."""

from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


class Five(Law):
    def __init__(self, terms):
        super().__init__(terms, "five")
        # A bit records equality of consecutive labels. Consecutive
        # equalities would repeat a label at distance two.
        e = list(range(2, 7))

        def doubled(row):
            return self.any([self.both(t, row[i-1]) for i, t in enumerate(row)])

        skip = -doubled(e)
        missing = -doubled([-t for t in e])
        self.finish([skip, missing])
        self.control = terms.neg(self.sym(self.both(-doubled(e[:4]), -doubled([-t for t in e[:4]]))))


class Six(Law):
    def __init__(self, terms):
        super().__init__(terms, "six")
        # On the two sides of site zero, mark the two neighbours
        # of those neighbours other than zero.
        def flag(x, n):
            return -self.any([-t if n >> j & 1 else t for j, t in enumerate(x)])

        def arm(x, right):
            return self.any([self.both(right, flag(x, 2)), self.both(-right, flag(x, 4))])

        def beside_three(x):
            return self.any([flag(x, 2), flag(x, 4)])

        a, b = [2, 3, 4], [5, 6, 7]
        first, second = 8, 9
        valid = self.both(self.xor(first, second), self.both(arm(a, first), arm(b, second)))
        self.finish([valid, -self.both(beside_three(a), beside_three(b))])


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    (skip, missing), (valid, fail) = [tuple(map(read, parts(neg(c.goal)))) for c in cases]

    def near(i, j):
        return 0 <= i < 6 and 0 <= j < 6 and (i-j) % 6 in (1, 5)

    for bits in range(1024):
        row = format(bits & 31, "05b")
        require((skip >> bits) & 1 == ("11" not in row + row[:1]), "two-step exclusion")
        require((missing >> bits) & 1 == ("00" not in row + row[:1]), "no distinct triple")
        a, b = bits & 7, bits >> 3 & 7
        i, j = (1 if bits & 64 else 5), (1 if bits & 128 else 5)
        ok = i != j and a != 0 and b != 0 and near(i, a) and near(j, b)
        require((valid >> bits) & 1 == ok, "hexagon positions")
        require((fail >> bits) & 1 == (not (near(a, 3) and near(b, 3))), "common site")
    require(all(read(c.goal) == full for c in cases), "middle edge rules")
    require(read(cases[0].control) != full, "even ring control")


def main(um, bridge, dk, folder):
    def cases(terms):
        return [Five(terms), Six(terms)]

    prove_laws(um, bridge, dk, folder, 4, cases, inspect, lambda laws: laws[0].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
