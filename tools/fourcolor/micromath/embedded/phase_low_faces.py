"""Local implications for the shared three-colour rule on pentagons.

The first row looks at the five neighbours. The second row takes
the two small-face flags and two nonzero colours on a dual edge.
"""

from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


class Ring(Law):
    def __init__(self, terms):
        super().__init__(terms, "gap")
        require(len(terms.inputs) == 10, "two five-bit words")
        x = tuple(range(2, 7))

        def at_least(n):
            return self.any(-self.any(-a for a in row) for row in combinations(x, n))

        pairs = [self.both(x[i-1], x[i]) for i in range(5)]
        clear = -self.any(self.both(x[i-2], pairs[i]) for i in range(5))
        two = self.any(self.both(a, b) for a, b in combinations(pairs, 2))
        bad = self.any([at_least(4), two, self.both(at_least(3), -self.any(pairs))])
        self.fields = list(map(self.sym, (clear, bad, two)))
        self.finish([clear, bad])
        self.broken = terms.neg(terms.conjoin([self.sym(clear), self.sym(at_least(3))]))


class Edge(Law):
    def __init__(self, terms):
        super().__init__(terms, "extend")
        a, b, x, y, z, t = range(2, 8)
        different = self.any([self.xor(x, z), self.xor(y, t)])
        valid = -self.any([self.both(-x, -y), self.both(-z, -t),
                           self.both(self.both(a, b), -different)])
        distinct = self.any([self.xor(self.both(a, x), self.both(b, z)),
                             self.xor(self.both(a, y), self.both(b, t))])
        bad = self.xor(distinct, self.any([a, b]))
        self.fields = list(map(self.sym, (valid, bad, distinct)))
        self.finish([valid, bad])


def readback(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    require(tuple(s.n for s in cases) == ("gap", "extend"), "case order")
    for k, case in enumerate(cases):
        require(parts(neg(case.goal)) == tuple(case.fields[:2]), "claim")
        fields = list(map(read, case.fields))
        for word in range(1024):
            if k == 0:
                x = [(word >> i) & 1 for i in range(5)]
                given = all(x[i-2]+x[i-1]+x[i] < 3 for i in range(5))
                count = sum(x[i-1]*x[i] for i in range(5))
                result = given, sum(x) > 3 or count > 1 or (sum(x) >= 3 and not count), count > 1
            else:
                a, b = word & 1, (word >> 1) & 1
                u, v = (word >> 2) & 3, (word >> 4) & 3
                given = u != 0 and v != 0 and (not (a and b) or u != v)
                different = a*u != b*v
                result = given, different != bool(a or b), different
            require(tuple((v >> word) & 1 for v in fields) == result, "edge or ring")
        require(read(case.goal) == full, "valid implication")
    require((read(cases[0].broken) ^ full).bit_count() == 5 * 32, "degree three is possible")


def main(um, bridge, dk, folder):
    prove_laws(um, bridge, dk, folder, 4,
               lambda t: [Ring(t), Edge(t)], readback, lambda cs: cs[0].broken)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
