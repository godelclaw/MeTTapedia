"""Two compatible palette choices in the joined-wing repair."""

from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


class Choice(Law):
    """Choose one allowed pair. Each side is given by its complete mask."""

    def first(self, options):
        return [self.both(t, -self.any(options[:i])) for i, t in enumerate(options)]

    def __init__(self, terms, shared):
        super().__init__(terms, "shared" if shared else "wing")
        left, right = list(range(2, 6)), list(range(6, 10))
        if shared:
            # Once P,Q have different colours there are four ordered
            # assignments to A,X. Both wings must accept the same one.
            available = [self.both(a, b) for a, b in zip(left, right)]
            feasible = self.any(available)
            self.l = self.r = self.first(available)
        else:
            # The adjacent vertices of a wing need distinct colours.
            # Postpone choosing the first until its partner has a reply.
            union = [self.any(pair) for pair in zip(left, right)]
            two = self.any([self.both(a, self.any(union[:i])) for i, a in enumerate(union)])
            feasible = self.both(two, self.both(self.any(left), self.any(right)))
            self.l = self.first([self.both(a, self.any(right[:i]+right[i+1:]))
                                 for i, a in enumerate(left)])
            self.r = self.first([self.both(b, -a) for a, b in zip(self.l, right)])

        good = []
        for i, a in enumerate(self.l):
            for j, b in enumerate(self.r):
                if (i == j) == shared:
                    good.append(self.both(self.both(a, left[i]), self.both(b, right[j])))
        self.finish([feasible, -self.any(good)])
        self.picks = [self.sym(t) for t in self.l + self.r]
        if shared:
            # The two diagonal pairs and the two off-diagonal pairs
            # have identical marginal masks, but no common witness.
            def all_marginals(row):
                return -self.any([-self.any([row[i], row[j]])
                                  for i, j in [(0, 1), (2, 3), (0, 2), (1, 3)]])
            full = self.both(all_marginals(left), all_marginals(right))
            self.control = self.sym(-self.both(full, -feasible))


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    for shared, case in enumerate(cases):
        can, fail = map(read, parts(neg(case.goal)))
        values = list(map(read, case.picks))
        for bits in range(1024):
            pairs = [(i, j) for i in range(4) for j in range(4)
                     if (i == j) == shared and bits >> i & 1 and bits >> (j+4) & 1]
            require((can >> bits) & 1 == bool(pairs), "feasible pair")
            mask = sum(((v >> bits) & 1) << i for i, v in enumerate(values))
            if pairs:
                i, j = min(pairs)
                require(mask == (1 << i) | (16 << j), "first compatible pair")
            require((fail >> bits) & 1 == (not pairs), "witness test")
        require(read(case.goal) == full, "pair choice")
    require((read(cases[1].control) >> 0x69) & 1 == 0, "disjoint relations")


def main(um, bridge, dk, folder):
    def cases(terms):
        return [Choice(terms, False), Choice(terms, True)]

    prove_laws(um, bridge, dk, folder, 4, cases, inspect, lambda laws: laws[1].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
