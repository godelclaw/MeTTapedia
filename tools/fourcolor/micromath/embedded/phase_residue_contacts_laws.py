"""Two-bit colour rules for contracting diamonds outside a reserved class."""

from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


NAMES = ("tips", "pinch", "reserve", "exterior")


class Diamond(Law):
    def __init__(self, terms, name):
        super().__init__(terms, name)
        require(len(terms.inputs) == 10, "common interface")
        a, b, x, y, c = [(i, i+1) for i in range(2, 12, 2)]

        def all_of(bits):
            return -self.any([-i for i in bits])

        def ne(r, s):
            return self.any([self.xor(i, j) for i, j in zip(r, s, strict=True)])

        if name == "tips":
            clear = all_of([ne(i, c) for i in (a, b, x, y)])
            cross = all_of([ne(i, j) for i in (a, b) for j in (x, y)])
            given = all_of([clear, cross, ne(a, b)])
            bad = ne(x, y)
            self.broken = terms.neg(terms.conjoin([self.sym(self.both(clear, cross)),
                                                   self.sym(bad)]))
        elif name == "pinch":
            # Keeping a and b incident with x or y after identifying the tips.
            given = all_of([-ne(x, y), ne(x, a), ne(y, b), ne(x, c)])
            bad = self.any([-ne(y, a), -ne(x, b), -ne(y, c)])
        elif name == "reserve":
            # In a proper colouring the reserved colour cannot be adjacent to itself.
            given = self.both(-ne(x, c), ne(x, y))
            bad = -ne(y, c)
        else:
            # Through two changes of palette the chosen set stays fixed off the region.
            # x, y and c are the three readings of one vertex, in order.
            given = all_of([-self.xor(ne(x, a), ne(y, b)), -self.xor(ne(y, b), ne(c, a))])
            bad = self.xor(ne(x, a), ne(c, a))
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
            a, b, x, y, c = [(word >> i) & 3 for i in range(0, 10, 2)]
            if case.n == "tips":
                base = c not in (a, b, x, y) and not {x, y} & {a, b}
                given, bad = base and a != b, x != y
                if base and bad:
                    broken |= 1 << word
            elif case.n == "pinch":
                given = x == y and x != a and y != b and x != c
                bad = y == a or x == b or y == c
            elif case.n == "reserve":
                given, bad = x == c and x != y, y == c
            else:
                given = (x == a) == (y == b) == (c == a)
                bad = (x == a) != (c == a)
            require(tuple((r >> word) & 1 for r in fields) == (given, bad), case.n)
        require(read(case.goal) == full, "valid implication")
        if case.n == "tips":
            require(read(case.broken) ^ full == broken != 0, "missing common edge")
            print("failures without the common edge", broken.bit_count())


def main(um, bridge, dk, folder):
    prove_laws(um, bridge, dk, folder, 4,
               lambda t: [Diamond(t, name) for name in NAMES],
               readback, lambda cs: cs[0].broken)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
