"""The local arithmetic of the weighted incidence argument."""

from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


class Five(Law):
    """Three positions must each receive at least two units."""

    def __init__(self, terms):
        super().__init__(terms, "five")
        free = list(range(2, 7))
        paid = list(range(7, 12))
        runs, wrong = [], []
        for i, t in enumerate(free):
            run = self.both(self.both(free[i-2], free[i-1]), t)
            shared = self.both(-free[i-1], -t)
            runs.append(run)
            wrong.append(self.both(run, -self.both(paid[i-1], paid[i])))
            wrong.append(self.both(shared, -paid[i]))
        premise = self.both(self.any(runs), -self.any(wrong))
        ge = [1] + [-1]*3
        for bit in paid:
            for j in range(3, 0, -1):
                ge[j] = self.any([ge[j], self.both(bit, ge[j-1])])
        self.finish([premise, -ge[3]])


class Edge(Law):
    """Equality on both incident edges forces an even central weight."""

    def __init__(self, terms):
        super().__init__(terms, "edge")

        # Each pair states weight at least one, at least two.
        left, middle, right = (2, 3), (4, 5), (6, 7)

        def one(x):
            return self.both(x[0], -x[1])

        def saturated(x, y):
            return self.any([self.both(-x[0], y[1]), self.both(one(x), one(y)),
                             self.both(x[1], -y[0])])

        valid = -self.any([self.both(-x, y) for x, y in (left, middle, right)])
        tight = self.both(valid, self.both(saturated(left, middle), saturated(middle, right)))
        space = -self.both(one(middle), self.both(left[0], right[0]))
        self.finish([self.both(tight, space), one(middle)])
        self.control = terms.neg(self.sym(self.both(tight, one(middle))))


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    (premise, short), (tight, odd) = [tuple(map(read, parts(neg(c.goal)))) for c in cases]
    for bits in range(1024):
        free = [(bits >> i) & 1 for i in range(5)]
        paid = [(bits >> (5+i)) & 1 for i in range(5)]
        runs = [i for i in range(5) if free[i-1] and free[i] and free[(i+1) % 5]]
        shared = [i for i in range(5) if not free[i-1] and not free[i]]
        ok = bool(runs) and all(paid[i] and paid[(i+1) % 5] for i in runs)
        ok = ok and all(paid[i] for i in shared)
        require((premise >> bits) & 1 == ok, "site conditions")
        require((short >> bits) & 1 == (sum(paid) < 3), "receipt threshold")
        row = [bits >> (2*i) & 3 for i in range(3)]
        x, y, z = (r.bit_count() for r in row)
        ok = 2 not in row and x+y == y+z == 2 and (y != 1 or min(x, z) == 0)
        require((tight >> bits) & 1 == ok, "equality on both sides")
        require((odd >> bits) & 1 == (row[1] == 1), "central weight")
    require(all(read(c.goal) == full for c in cases), "weighted rules")
    require(read(cases[1].control) != full, "omitted empty neighbour")


def main(um, bridge, dk, folder):
    def cases(terms):
        return [Five(terms), Edge(terms)]

    prove_laws(um, bridge, dk, folder, 4, cases, inspect, lambda laws: laws[1].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
