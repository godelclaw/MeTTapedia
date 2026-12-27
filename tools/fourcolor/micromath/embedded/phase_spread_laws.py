"""Four local laws for alternating runs and shared midpoint colours."""

from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


NAMES = ("lens", "triangle", "corner", "walk")


class Spread(Law):
    def __init__(self, terms, name):
        super().__init__(terms, name)
        require(len(terms.inputs) == 10, "common interface")
        a, b, c, u, v = [(i, i+1) for i in range(2, 12, 2)]

        def all_of(bits):
            return -self.any([-i for i in bits])

        def plus(r, s):
            return tuple(self.xor(i, j) for i, j in zip(r, s, strict=True))

        def ne(r, s):
            return self.any(plus(r, s))

        if name == "lens":
            # Two old vertices use zero. Each new triangle has differences
            # b, c and b+c. Dropping b != c can give a zero seam.
            base = self.both(self.any(b), self.any(c))
            given = self.both(base, ne(b, c))
            z = plus(b, c)
            bad = self.any([-self.any(z), -ne(z, b), -ne(z, c)])
            self.broken = terms.neg(terms.conjoin([self.sym(base), self.sym(bad)]))
        elif name == "triangle":
            # The three neighbours of zero in a triangle use the three live names.
            given = all_of([*(self.any(x) for x in (a, b, c)),
                            ne(a, b), ne(a, c), ne(b, c)])
            bad = self.any(plus(a, plus(b, c)))
        elif name == "corner":
            # The two unmarked sides agree with the level at their
            # common vertex. Turning onto the third keeps that level.
            given = all_of([-self.xor(a[0], b[0]), -self.xor(b[0], c[0]),
                            -self.xor(b[0], u[0])])
            bad = self.any([self.xor(a[0], u[0]), self.xor(c[0], u[0])])
        else:
            # Traverse a clear side, one optional clear side, a marked side
            # and the first clear side of the next run.
            given = all_of([-self.xor(a[0], b[0]), -self.xor(b[0], c[0]),
                            self.xor(c[0], u[0]), -self.xor(u[0], v[0])])
            bad = -self.xor(a[0], v[0])
        self.fields = list(map(self.sym, (given, bad)))
        self.finish([given, bad])


def readback(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    require(tuple(s.n for s in cases) == NAMES, "case order")
    for case in cases:
        require(parts(neg(case.goal)) == tuple(case.fields), "claim")
        fields = list(map(read, case.fields))
        broken = count = 0
        for word in range(1024):
            a, b, c, u, v = [(word >> i) & 3 for i in range(0, 10, 2)]
            if case.n == "lens":
                base = 0 not in (b, c)
                given, bad = base and b != c, b ^ c in (0, b, c)
                if base and bad:
                    broken |= 1 << word
            elif case.n == "triangle":
                given, bad = {a, b, c} == {1, 2, 3}, (a ^ b ^ c) != 0
            elif case.n == "corner":
                given = a % 2 == b % 2 == c % 2 == u % 2
                bad = a % 2 != u % 2 or c % 2 != u % 2
            else:
                given = a % 2 == b % 2 == c % 2 != u % 2 == v % 2
                bad = a % 2 == v % 2
            count += given
            require(tuple((r >> word) & 1 for r in fields) == (given, bad), case.n)
        require(count > 0 and read(case.goal) == full, "nonvacuous implication")
        if case.n == "lens":
            require(read(case.broken) ^ full == broken != 0, "missing separation")
            print("failures without midpoint separation", broken.bit_count())


def main(um, bridge, dk, folder):
    prove_laws(um, bridge, dk, folder, 4,
               lambda t: [Spread(t, name) for name in NAMES],
               readback, lambda cs: cs[0].broken)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
