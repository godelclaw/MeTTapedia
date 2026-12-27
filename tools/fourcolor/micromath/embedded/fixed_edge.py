"""Keep a named edge fixed while exchanging the two colour pairs.

The cut omits position zero. If the last position lies inside, the
pair containing colour one is switched on the other side. For the
axis pairing zero with one this case is excluded by the turn test.
"""

from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


class Fixed(Law):
    def __init__(self, terms, difference):
        super().__init__(terms, "fixed" + str(difference))
        self.difference = difference
        x, y, side, last, first, second, u, v, zero_moves, one_moves = range(2, 12)

        def pair(a, b):
            return {1: b, 2: a, 3: self.xor(a, b)}[difference]

        def enabled(p):
            return self.any([self.both(-p, first), self.both(p, second)])

        def adjusted(a, b, inside):
            p = pair(a, b)
            reverse = self.both(last, -p if difference == 1 else p)
            return self.both(enabled(p), self.xor(inside, reverse))

        def agrees(swap):
            lo = self.xor(x, swap) if difference & 1 else x
            hi = self.xor(y, swap) if difference & 2 else y
            return self.both(-self.xor(u, lo), -self.xor(v, hi))

        def report(moves, left, right):
            flags = self.both(-self.xor(zero_moves, left), -self.xor(one_moves, right))
            return self.both(agrees(moves), flags)

        a = report(adjusted(x, y, side), adjusted(-1, -1, -1), adjusted(1, -1, last))
        normal = self.both(side, enabled(pair(x, y)))
        # In the original coordinates, perform the ordinary switch,
        # then globally relabel the pair at the final position.
        moved = self.both(last, first if difference == 1 else second)
        relevant = self.both(moved, -pair(x, y) if difference == 1 else pair(x, y))
        b = report(self.xor(normal, relevant), -1, -1)
        valid = -last if difference == 1 else 1
        self.finish([self.both(valid, a), -b])
        wrong = report(normal, -1, -1)
        self.control = terms.neg(terms.conjoin([self.sym(self.constraints[0]), self.sym(-wrong)]))


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    for law in cases:
        premise, denied = map(read, parts(neg(law.goal)))
        d = law.difference
        for bits in range(1024):
            colour, side, last = bits & 3, (bits >> 2) & 1, (bits >> 3) & 1
            switches = bits >> 4
            def change(x, inside):
                pair = 0 if x == 0 or x == d else 1
                return (switches >> pair) & inside & 1

            after = colour ^ (d if change(colour, side) else 0)
            if change(1, last) and after in (1, 1 ^ d):
                after ^= d
            agrees = bits >> 6 == after
            valid = d != 1 or not last
            require((premise >> bits) & 1 == (valid and agrees), "anchored report")
            require((denied >> bits) & 1 == (not agrees), "relabelled report")
        require(read(law.goal) == full, law.n)
        if d != 1:
            require(read(law.control) != full, "forgot the relabelling")


def main(um, bridge, dk, folder):
    def cases(terms):
        return [Fixed(terms, d) for d in (1, 2, 3)]

    prove_laws(um, bridge, dk, folder, 4, cases, inspect, lambda laws: laws[-1].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
