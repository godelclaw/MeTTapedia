"""Two-bit laws for propagating, counting and extracting a strip exchange."""

from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


NAMES = ("propagate", "charge", "strand", "close")


class Strip(Law):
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
        if name == "propagate":
            # The next vertex sees two edge colours other than a.
            # Their sum has to be a if the outgoing wire is live.
            base = all_of([self.any(a), self.any(b), self.any(c), ne(a, b), ne(a, c)])
            given, bad = self.both(base, self.any(x)), ne(x, a)
            self.broken = terms.neg(terms.conjoin([self.sym(base), self.sym(bad)]))
        elif name == "charge":
            given = ne(x, y)
            bad = all_of([-ne(b, u), -ne(c, v)])
        elif name == "strand":
            # Both triples are proper and each edge retains membership
            # in the fixed colour a. The change follows the other two.
            fixed = all_of([-self.xor(ne(i, a), ne(j, a))
                            for i, j in ((b, u), (c, v), (x, y))])
            given = all_of([*(self.any(i) for i in (a, b, c, u, v, x, y)),
                            fixed, ne(b, u), ne(a, c)])
            bad = -ne(c, v)
        else:
            # The two sides have equal sums. A split allows the same
            # missing colour on both sides.
            given = all_of([*(self.any(i) for i in (b, c, u, v)), -ne(x, y), ne(b, c)])
            bad = self.any([-self.any(x), *(-ne(x, i) for i in (b, c, u, v))])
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
            if case.n == "propagate":
                base = 0 not in (a, b, c) and a not in (b, c)
                given, bad = base and x != 0, x != a
                if base and bad:
                    broken |= 1 << word
            elif case.n == "charge":
                given, bad = x != y, (b, c) == (u, v)
            elif case.n == "strand":
                first, second = (b, c, x), (u, v, y)
                fixed = [i == a for i in first] == [i == a for i in second]
                given = 0 not in (a, *first, *second) and fixed and b != u and a != c
                bad = c == v
            else:
                given = 0 not in (b, c, u, v) and x == y and b != c
                bad = x in (0, b, c, u, v)
            count += given
            require(tuple((r >> word) & 1 for r in fields) == (given, bad), case.n)
        require(count > 0 and read(case.goal) == full, "nonvacuous implication")
        if case.n == "propagate":
            require(read(case.broken) ^ full == broken != 0, "missing live wire")
            print("failures without the live wire", broken.bit_count())


def main(um, bridge, dk, folder):
    prove_laws(um, bridge, dk, folder, 4,
               lambda t: [Strip(t, name) for name in NAMES],
               readback, lambda cs: cs[0].broken)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
