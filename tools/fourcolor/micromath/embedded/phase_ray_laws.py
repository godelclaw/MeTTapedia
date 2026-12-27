"""Two incoming rays on a pentagon and their forced hexagons."""

from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


class Rays(Law):
    def __init__(self, terms, name):
        super().__init__(terms, name)
        require(len(terms.inputs) == 10, "five directions and five hexagon flags")
        direction, six = range(2, 7), range(7, 12)

        def every(bits):
            return -self.any([-k for k in bits])

        def pair(gap):
            return self.any([self.both(d, direction[(i + gap) % 5])
                             for i, d in enumerate(direction)])

        spread = [self.any([direction[(i + k) % 5] for k in (-1, 0, 1)]) for i in range(5)]
        if name == "cover":
            valid = every(self.any([-s, h]) for s, h in zip(spread, six))
            given = self.both(valid, pair(2))
            bad = -every(six)
            weak = self.both(valid, self.any([pair(1), pair(2)]))
            self.broken = terms.neg(terms.conjoin([self.sym(weak), self.sym(bad)]))
        else:
            given = -pair(2)
            bad = every(spread)
        self.fields = list(map(self.sym, (given, bad)))
        self.finish([given, bad])


def readback(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    require(tuple(case.n for case in cases) == ("cover", "converse"), "order")
    for case in cases:
        require(parts(neg(case.goal)) == tuple(case.fields), "statement shape")
        fields = list(map(read, case.fields))
        broken = count = 0
        for word in range(1024):
            rays = {i for i in range(5) if word & (1 << i)}
            hexagons = {i for i in range(5) if word & (32 << i)}
            spread = {(i + j) % 5 for i in rays for j in (0, 1, 4)}
            short = any(rays <= {i, (i + 1) % 5} for i in range(5))
            if case.n == "cover":
                given = spread <= hexagons and not short
                bad = len(hexagons) < 5
                if spread <= hexagons and len(rays) >= 2 and bad:
                    broken |= 1 << word
            else:
                given = short
                bad = len(spread) == 5
            require(tuple((r >> word) & 1 for r in fields) == (given, bad), case.n)
            count += given
        require(count > 0 and read(case.goal) == full, "law")
        if case.n == "cover":
            require(read(case.broken) ^ full == broken and broken.bit_count() == 5,
                    "one counterexample at each adjacent pair")
        print(case.n, count, "applicable assignments")


def main(um, bridge, dk, folder):
    prove_laws(um, bridge, dk, folder, 4,
               lambda t: [Rays(t, name) for name in ("cover", "converse")],
               readback, lambda cs: cs[0].broken)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
