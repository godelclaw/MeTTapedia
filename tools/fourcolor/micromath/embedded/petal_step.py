"""A joint petal step and the three short spacing tests for a heptagon."""

from itertools import combinations
from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


class Step(Law):
    def __init__(self, terms):
        super().__init__(terms, "step")
        prefix, tile = range(2, 6), range(6, 10)
        match = [self.both(j, k) for j, k in zip(prefix, tile)]
        # Hold the first and hub colours fixed. The final two bits select
        # the next petal, which may be the first petal on closing the row.
        selected = [self.both(10 if i & 1 else -10, 11 if i & 2 else -11) for i in range(4)]
        many = self.any([self.both(j, k) for j, k in combinations(match, 2)])
        here = self.any([self.both(s, j) for s, j in zip(selected, match)])
        self.actual = self.any([self.both(-s, j) for s, j in zip(selected, match)])
        self.fast = self.any([many, self.both(self.any(match), -here)])
        self.finish([self.any([self.actual, self.fast]), -self.both(self.actual, self.fast)])
        independent = self.both(self.any(prefix), self.any(tile))
        self.control = terms.neg(self.sym(self.both(independent, -self.any(match))))


class Marks(Law):
    def __init__(self, terms, n):
        super().__init__(terms, str(n))
        marks = range(2, 2+n)
        self.nsites = n

        def both(i, j):
            return self.both(marks[i], marks[j])

        if n == 5:
            forbidden = [both(i, j) for i, j in combinations(range(n), 2) if j-i in (2, 3)]
        else:
            forbidden = [both(i, (i+d) % n) for i in range(n) for d in (2, 3)]
        if n == 7:
            two = self.any([both(i, j) for i, j in combinations(range(n), 2)])
            adjacent = self.any([both(i, (i+1) % n) for i in range(n)])
            failure = self.both(two, -adjacent)
        else:
            failure = self.any([self.both(self.both(i, j), k)
                                for i, j, k in combinations(marks, 3)])
        self.finish([-self.any(forbidden), failure])


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    first, *rest = cases
    current, fast = read(first.sym(first.actual)), read(first.sym(first.fast))
    either, unpaired = map(read, parts(neg(first.goal)))
    require(either == (current | fast) and unpaired == (full ^ (current & fast)), "disagreement")
    require(read(first.goal) == full, "next petal")
    require(read(first.control) != full, "unrelated witnesses")
    for bits in range(1024):
        prefix, tile, nxt = bits & 15, (bits >> 4) & 15, bits >> 8
        joint = prefix & tile
        ok = any(j != nxt and joint & (1 << j) for j in range(4))
        require((current >> bits) & 1 == ok, "shared colour")
        require((fast >> bits) & 1 == (joint not in (0, 1 << nxt)), "one forbidden colour")
    for law in rest:
        legal, bad = map(read, parts(neg(law.goal)))
        n = law.nsites
        for bits in range(1024):
            sites = [i for i in range(n) if bits & (1 << i)]
            distances = {j-i for i, j in combinations(sites, 2)}
            if n != 5:
                distances |= {n-d for d in distances}
            require((legal >> bits) & 1 == distances.isdisjoint({2, 3}), "spacing")
            failure = (len(sites) > 1 and 1 not in distances) if n == 7 else len(sites) > 2
            require((bad >> bits) & 1 == failure, "positive contribution")
        require(read(law.goal) == full, law.n)


def main(um, bridge, dk, folder):
    def cases(terms):
        return [Step(terms), *(Marks(terms, n) for n in (5, 7, 8))]

    prove_laws(um, bridge, dk, folder, 4, cases, inspect, lambda laws: laws[0].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
