"""Arithmetic and equality cases for the rim of a large vertex."""

from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


class Count(Law):
    def at_least(self, bits, n):
        ge = [1] + [-1] * n
        for bit in bits:
            for j in range(n, 0, -1):
                ge[j] = self.any([ge[j], self.both(bit, ge[j-1])])
        return ge[n]


class Margin(Count):
    """The first three bits are pentagon flags. Four more encode unused units."""

    def __init__(self, terms):
        super().__init__(terms, "margin")
        p, y, q = range(2, 5)
        def ge(n):
            if n <= 0:
                return 1
            if n > 15:
                return -1
            test = 1
            for i in range(4):
                bit = 5+i
                test = self.both(bit, test) if n >> i & 1 else self.any([bit, test])
            return test

        pair = self.both(p, q)
        flanks = self.any([p, q])
        exact = [-flanks, self.both(flanks, -pair), pair]

        def check(bound):
            return self.any([self.both(case, ge(bound(k))) for k, case in enumerate(exact)])

        alone = check(lambda k: 6 + 2*k)
        share = self.any([-pair, ge(5)])
        legal = self.both(self.any([y, alone]), self.any([-y, share]))

        def below(middle):
            def fail(k):
                threshold = 10 + 10*k - 20*middle
                # Positive slack is required unless the window has two pentagons.
                least = (threshold + (k+middle != 2) + 2) // 3
                return max(least, 6+2*k-8*middle)
            return -check(fail)

        bad = self.any([self.both(-y, below(0)), self.both(y, below(1))])
        self.finish([legal, bad])
        self.control = terms.neg(self.sym(self.both(self.any([y, alone]), bad)))


class Opposite(Count):
    """Five of eight positions force a pair and an opposite pentagon."""

    def __init__(self, terms):
        super().__init__(terms, "octagon")
        x = list(range(2, 10)) * 2
        found = self.any([self.both(self.both(x[i], x[i+1]), self.any(x[i+4:i+6]))
                          for i in range(8)])
        self.finish([self.at_least(x[:8], 5), -found])


class Period(Count):
    """All windows tight leaves only rotations of 110 repeated three times."""

    def __init__(self, terms):
        super().__init__(terms, "nonagon")
        x = list(range(2, 11)) * 2
        off = self.any([self.any([-self.at_least(x[i:i+3], 2),
                                  self.at_least(x[i:i+3], 3)]) for i in range(9)])
        hits = [self.at_least([x[i+j] for j in (0, 1, 3, 4, 6, 7)], 6)
                for i in range(3)]
        self.finish([-off, -self.any(hits)])


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    pairs = [tuple(map(read, parts(neg(c.goal)))) for c in cases]
    for code in range(1024):
        x = [code >> i & 1 for i in range(10)]
        p, y, q = x[:3]
        units = code >> 3 & 15
        legal = (not (p and q) or units >= 5) if y else units >= 6+2*p+2*q
        score = 3*units + 20*y - 10*(1+p+q)
        bad = (score < 0 or (score == 0 and p+y+q != 2) or units+8*y < 6+2*p+2*q)
        a, b = x[:8]*2, x[:9]*2
        shape = any(a[i] and a[i+1] and any(a[i+4:i+6]) for i in range(8))
        triples = all(sum(b[i:i+3]) == 2 for i in range(9))
        turns = any(all(b[i+j] for j in (0, 1, 3, 4, 6, 7)) for i in range(3))
        expected = [(legal, bad), (sum(x[:8]) >= 5, not shape), (triples, not turns)]
        for (u, v), (premise, failure) in zip(pairs, expected):
            require((u >> code) & 1 == premise, "rim premise")
            require((v >> code) & 1 == failure, "rim obstruction")
    require(all(read(c.goal) == full for c in cases), "margin and equality")
    require(read(cases[0].control) != full, "sharing is necessary")


def main(um, bridge, dk, folder):
    def cases(terms):
        return [Margin(terms), Opposite(terms), Period(terms)]

    prove_laws(um, bridge, dk, folder, 4, cases, inspect, lambda laws: laws[0].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
