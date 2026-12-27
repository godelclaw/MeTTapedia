"""Difference colours and common-endpoint phases on an exposed seam."""

from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


NAMES = ("third", "reverse", "coordinate", "names", "repeat")


class Difference(Law):
    def __init__(self, terms, name):
        super().__init__(terms, name)
        require(len(terms.inputs) == 10, "common interface")
        a, b, c, d = [(i, i+1) for i in range(2, 10, 2)]
        u, v = 10, 11

        def plus(x, y):
            return tuple(map(self.xor, x, y))

        def ne(x, y):
            return self.any(plus(x, y))

        def bit(x, y):
            return self.any([self.both(x[0], y[0]), self.both(-x[0], y[1])])

        def pick(x, k):
            # 10 -> k1, 01 -> 1k, 11 -> k(!k).
            return self.any([-x[0], k]), self.any([-x[1], self.xor(k, x[0])])

        if name == "third":
            # Use d as a separate copy of the shared endpoint.
            triangle = self.both(self.both(ne(a, b), ne(d, c)), ne(b, c))
            given = self.both(triangle, -ne(a, d))
            bad = -ne(plus(a, b), plus(d, c))
            self.broken = terms.neg(terms.conjoin([self.sym(triangle), self.sym(bad)]))
        elif name == "reverse":
            given = ne(a, b)
            bad = self.any([ne(plus(a, b), plus(b, a)),
                            -self.any(plus(a, b))])
        elif name == "coordinate":
            given = self.both(self.any(a), -ne(a, plus(b, c)))
            bad = -self.xor(bit(a, b), bit(a, c))
        elif name == "names":
            given = self.any(a)
            bad = self.any([-self.any(pick(a, u)), -ne(a, pick(a, u))])
        else:
            require(name == "repeat", "case")
            given = self.both(self.any(a), self.xor(u, v))
            bad = -ne(pick(a, u), pick(a, v))
        self.fields = list(map(self.sym, (given, bad)))
        self.finish([given, bad])


def readback(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    require(tuple(s.n for s in cases) == NAMES, "case order")
    for case in cases:
        require(parts(neg(case.goal)) == tuple(case.fields), "claim")
        fields = list(map(read, case.fields))
        broken = 0
        for word in range(1024):
            a, b, c, d = [(word >> i) & 3 for i in (0, 2, 4, 6)]
            u, v = (word >> 8) & 1, word >> 9

            def pick(x, k):
                return ((3, 3), (2, 3), (1, 3), (2, 1))[x][k]

            if case.n == "third":
                triangle = a != b and d != c and b != c
                given = triangle and a == d
                bad = a ^ b == d ^ c
                if triangle and bad:
                    broken |= 1 << word
            elif case.n == "reverse":
                given = a != b
                bad = a ^ b != b ^ a or a ^ b == 0
            elif case.n == "coordinate":
                given = a != 0 and a == b ^ c
                bad = (b & (1 if a & 1 else 2)) == (c & (1 if a & 1 else 2))
            elif case.n == "names":
                given = a != 0
                bad = pick(a, u) in (0, a)
            else:
                given = a != 0 and u != v
                bad = pick(a, u) == pick(a, v)
            require(tuple((r >> word) & 1 for r in fields) == (given, bad), case.n)
        require(read(case.goal) == full, "valid implication")
        if case.n == "third":
            require(read(case.broken) ^ full == broken != 0, "detached endpoint")
            print("failures without shared endpoint", broken.bit_count())


def main(um, bridge, dk, folder):
    prove_laws(um, bridge, dk, folder, 4,
               lambda t: [Difference(t, name) for name in NAMES],
               readback, lambda cs: cs[0].broken)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
