"""Disk filling, the shared belt and two independent-position bounds."""

from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


NAMES = ("period", "disk", "transition", "five", "saturation")


class Block(Law):
    def __init__(self, terms, name):
        super().__init__(terms, name)
        require(len(terms.inputs) == 10, "common interface")
        h, a, b, d, e = [(i, i+1) for i in range(2, 12, 2)]

        def plus(x, y):
            return tuple(map(self.xor, x, y))

        def ne(x, y):
            return self.any(plus(x, y))

        def all_of(bits):
            return -self.any([-i for i in bits])

        if name == "period":
            # Two triples share an edge. Detach the second opposite
            # position from the omitted-colour condition in the control.
            same = all_of([ne(i, j) for i, j in combinations([h, a, b, d], 2)]
                          + [ne(a, e), ne(b, e)])
            given = self.both(same, ne(h, e))
            bad = ne(d, e)
            self.broken = terms.neg(terms.conjoin([self.sym(same), self.sym(bad)]))
        elif name == "disk":
            # Three consecutive rim positions a,b,d and a pole h.
            given = all_of([ne(h, a), ne(h, b), ne(h, d), ne(a, b), ne(b, d)])
            q = plus(plus(h, b), d)
            bad = self.any([-ne(h, b), -ne(a, b), -ne(b, d),
                            -ne(q, h), -ne(q, b), -ne(q, d)])
        elif name == "transition":
            # A copied upper and lower entry meet at a seam.
            given = all_of([ne(h, a), ne(a, b), -ne(h, d), -ne(b, e)])
            bad = self.any([-ne(d, a), -ne(e, a)])
        else:
            # Put the two U positions first in the front wheel.
            # In the back wheel the order is Y,Q',C',C,Q.
            rim = list(range(2, 7))
            pairs = [self.both(t, rim[i-1]) for i, t in enumerate(rim)]
            if name == "five":
                given = -self.any(pairs)
                bad = self.any([all_of(t) for t in combinations(rim, 3)])
            else:
                require(name == "saturation", name)
                # Every triple costs at least 20. The only pairs
                # reaching 20 have Y as one member.
                triple = self.any([all_of(t) for t in combinations(rim, 3)])
                pair = self.both(rim[0], self.any(rim[1:]))
                given = self.both(-self.any(pairs), self.any([triple, pair]))
                bad = self.any([-rim[0], -self.any(rim[2:4])])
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
            h, a, b, d, e = [(word >> i) & 3 for i in range(0, 10, 2)]
            if case.n == "period":
                same = len({h, a, b, d}) == 4 and e not in (a, b)
                given, bad = same and h != e, e != d
                if same and bad:
                    broken |= 1 << word
            elif case.n == "disk":
                given = h not in (a, b, d) and a != b and b != d
                bad = h == b or a == b or b == d or (h ^ b ^ d) in (h, b, d)
            elif case.n == "transition":
                given = h != a and a != b and h == d and b == e
                bad = a in (d, e)
            else:
                r = [(word >> i) & 1 for i in range(5)]
                independent = all(x+y <= 1 for x, y in zip(r, r[-1:]+r))
                if case.n == "five":
                    given, bad = independent, sum(r) >= 3
                else:
                    cost = sum(i*j for i, j in zip(r, (12, 9, 8, 8, 9)))
                    given = independent and cost >= 20
                    bad = not r[0] or not any(r[2:4])
            require(tuple((r >> word) & 1 for r in fields) == (given, bad), case.n)
        require(read(case.goal) == full, "valid implication")
        if case.n == "period":
            require(read(case.broken) ^ full == broken != 0, "missing avoidance")
            print("failures without common omitted colour", broken.bit_count())


def main(um, bridge, dk, folder):
    prove_laws(um, bridge, dk, folder, 4,
               lambda t: [Block(t, name) for name in NAMES],
               readback, lambda cs: cs[0].broken)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
