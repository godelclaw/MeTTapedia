"""Ternary residue laws for shared changes, checked as Boolean consequences."""

from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


NAMES = ("forced", "avoid", "collision", "triangle", "reading")


class Block(Law):
    def __init__(self, terms, name):
        super().__init__(terms, name)
        require(len(terms.inputs) == 10, "common interface")

        # Each pair represents its low bit minus its high bit modulo three.
        def trit(i):
            return self.both(i, -i-1), self.both(-i, i+1)

        x, y, u, v, _ = [trit(i) for i in range(2, 12, 2)]

        def all_of(bits):
            return -self.any([-i for i in bits])

        def neg(a):
            return a[1], a[0]

        def plus(a, b):
            def digit(i):
                return self.any([self.both(a[i], -self.any(b)),
                                 self.both(b[i], -self.any(a)),
                                 self.both(a[1-i], b[1-i])])
            return digit(0), digit(1)

        def ne(a, b):
            return self.any(plus(a, neg(b)))

        if name == "forced":
            base = all_of([self.any(x), self.any(y), -self.any(plus(plus(x, y), u))])
            given = self.both(base, self.any(u))
            bad = ne(x, y)
            self.broken = terms.neg(terms.conjoin([self.sym(base), self.sym(bad)]))
        elif name == "avoid":
            given = self.both(self.any(u), self.any(v))
            steps = [(x, y), (plus(x, u), plus(y, v)), (plus(x, neg(u)), plus(y, neg(v)))]
            bad = all_of([-self.both(self.any(i), self.any(j)) for i, j in steps])
        elif name == "collision":
            given = ne(u, v)
            ties = [-ne(x, y), -ne(plus(x, u), plus(y, v)),
                    -ne(plus(x, neg(u)), plus(y, neg(v)))]
            bad = self.any([-self.any(ties)] + [self.both(i, j) for i, j in combinations(ties, 2)])
        elif name == "triangle":
            given = -self.any(plus(plus(x, y), u))
            bad = ne(plus(u, neg(y)), plus(y, neg(x)))
        else:
            given = self.any(y)
            bad = ne(plus(plus(x, neg(y)), neg(plus(x, y))), y)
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
            x, y, u, v, _ = [((word >> i) & 3) % 3 for i in range(0, 10, 2)]
            if case.n == "forced":
                base = x*y != 0 and (x+y+u) % 3 == 0
                given, bad = base and u != 0, x != y
                if base and bad:
                    broken |= 1 << word
            elif case.n == "avoid":
                given = u*v != 0
                bad = all(((x+t*u)*(y+t*v)) % 3 == 0 for t in range(3))
            elif case.n == "collision":
                given = u != v
                bad = sum((x-y+t*(u-v)) % 3 == 0 for t in range(3)) != 1
            elif case.n == "triangle":
                given = (x+y+u) % 3 == 0
                bad = (u-y) % 3 != (y-x) % 3
            else:
                given, bad = y != 0, ((x-y)-(x+y)) % 3 != y
            require(tuple((r >> word) & 1 for r in fields) == (given, bad), case.n)
        require(read(case.goal) == full, "valid implication")
        if case.n == "forced":
            require(read(case.broken) ^ full == broken != 0, "missing unit")
            print("failures without third unit", broken.bit_count())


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
