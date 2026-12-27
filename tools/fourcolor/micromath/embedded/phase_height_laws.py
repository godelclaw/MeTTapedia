"""Two-bit laws for a protected opening and a matching-based colouring."""

from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


NAMES = ("interior", "ports", "parity", "matching")


class Height(Law):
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

        x, y = plus(b, c), plus(u, v)
        if name == "interior":
            # The triple b,c,b+c contains each live colour exactly once.
            base = all_of([self.any(i) for i in (b, c, x)])
            given = self.both(base, self.any(a))
            bad = all_of([ne(i, a) for i in (b, c, x)])
            self.broken = terms.neg(terms.conjoin([self.sym(base), self.sym(bad)]))
        elif name == "ports":
            # The parity of the number of copies of a is the same on each side.
            given = all_of([*(self.any(i) for i in (a, b, c, u, v)), -ne(x, y)])
            bad = self.xor(self.xor(ne(b, a), ne(c, a)), self.xor(ne(u, a), ne(v, a)))
        elif name == "parity":
            # A path is summarized by its endpoint signs and its length parity.
            given = all_of([-self.xor(self.xor(a[0], b[0]), u[0]),
                            -self.xor(self.xor(b[0], c[0]), v[0])])
            bad = self.xor(self.xor(a[0], c[0]), y[0])
        else:
            # At a matching edge use colour 1. On the other two edges
            # use 2 or 3 according to the signs of the other endpoint
            # and the cycle phase. Both signs flip, and phases differ.
            given = all_of([self.xor(a[0], b[0]), self.xor(a[0], c[0]),
                            self.xor(u[0], v[0])])
            bad = -self.xor(self.xor(b[0], u[0]), self.xor(c[0], v[0]))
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
            x, y = b ^ c, u ^ v
            if case.n == "interior":
                base = 0 not in (b, c, x)
                given, bad = base and a != 0, a not in (b, c, x)
                if base and bad:
                    broken |= 1 << word
            elif case.n == "ports":
                given = 0 not in (a, b, c, u, v) and x == y
                bad = (b, c, u, v).count(a) % 2 == 1
            elif case.n == "parity":
                given = (a ^ b ^ u) % 2 == (b ^ c ^ v) % 2 == 0
                bad = (a ^ c ^ u ^ v) % 2 == 1
            else:
                given = (a ^ b) % 2 == (a ^ c) % 2 == (u ^ v) % 2 == 1
                bad = {1, 2+(b ^ u) % 2, 2+(c ^ v) % 2} != {1, 2, 3}
            count += given
            require(tuple((r >> word) & 1 for r in fields) == (given, bad), case.n)
        require(count > 0 and read(case.goal) == full, "nonvacuous implication")
        if case.n == "interior":
            require(read(case.broken) ^ full == broken != 0, "zero colour")
            print("failures without a live target", broken.bit_count())


def main(um, bridge, dk, folder):
    prove_laws(um, bridge, dk, folder, 4,
               lambda t: [Height(t, name) for name in NAMES],
               readback, lambda cs: cs[0].broken)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
