"""Local rules for exchanging two adjacent spokes through two alternating rings."""

from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


NAMES = ("back", "cell", "exchange", "access", "binary")


class Zigzag(Law):
    def __init__(self, terms, name):
        super().__init__(terms, name)
        require(len(terms.inputs) == 10, "five two-bit colours")
        a, b, x, y, z = [(i, i+1) for i in range(2, 12, 2)]

        def all_of(*bits):
            return -self.any([-i for i in bits])

        def add(i, j):
            return tuple(self.xor(t, u) for t, u in zip(i, j, strict=True))

        def eq(i, j):
            return -self.any(add(i, j))

        def triple(i, j, k):
            return all_of(-eq(i, j), -eq(j, k), -eq(i, k))

        def cell(i, j, k, m):
            return self.both(-eq(i, j), self.any([
                self.both(eq(k, i), eq(m, j)), self.both(eq(k, j), eq(m, i))
            ]))

        live = all_of(*(self.any(i) for i in (a, b, x, y, z)))
        if name == "back":
            first = self.both(live, triple(y, a, b))
            given = self.both(first, triple(a, x, z))
            bad = -cell(b, y, x, z)
            self.broken = terms.neg(terms.conjoin([self.sym(first), self.sym(bad)]))
        elif name == "cell":
            given = self.both(live, cell(a, x, y, b))
            c = add(a, x)
            bad = -self.both(triple(a, x, c), triple(y, b, c))
        elif name == "exchange":
            # Swapping a and b keeps the output pair (x,y) and the carry z.
            given = all_of(live, triple(a, b, x), triple(x, y, z))
            bad = -all_of(cell(x, a, x, a), cell(a, b, y, z),
                          cell(x, b, x, b), cell(b, a, y, z))
        elif name == "access":
            given = all_of(live, -eq(a, b), self.any([eq(y, i) for i in (a, b, x)]))
            bad = -self.any([self.both(-eq(i, x), self.any([eq(i, y), eq(x, y)]))
                             for i in (a, b)])
        else:
            given = all_of(live, cell(a, x, y, b), -eq(x, z), -eq(y, z))
            idle = all_of(eq(a, z), eq(b, z), eq(x, y))
            move = self.both(eq(add(a, x), z), eq(add(b, y), z))
            bad = -self.any([idle, move])
        self.fields = list(map(self.sym, (given, bad)))
        self.finish([given, bad])


def readback(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    require(tuple(s.n for s in cases) == NAMES, "law order")

    def triple(i, j, k):
        return len({i, j, k}) == 3

    def cell(i, j, k, m):
        return i != j and {i, j} == {k, m}

    for case in cases:
        require(parts(neg(case.goal)) == tuple(case.fields), "statement shape")
        fields = list(map(read, case.fields))
        broken = count = 0
        for word in range(1024):
            a, b, x, y, z = [(word >> i) & 3 for i in range(0, 10, 2)]
            live = min(a, b, x, y, z) > 0
            if case.n == "back":
                first = live and triple(y, a, b)
                given, bad = first and triple(a, x, z), not cell(b, y, x, z)
                if first and bad:
                    broken |= 1 << word
            elif case.n == "cell":
                given = live and cell(a, x, y, b)
                bad = not (triple(a, x, a ^ x) and triple(y, b, a ^ x))
            elif case.n == "exchange":
                given = live and triple(a, b, x) and triple(x, y, z)
                bad = not all(cell(x, i, x, i) and cell(i, j, y, z)
                              for i, j in ((a, b), (b, a)))
            elif case.n == "access":
                given = live and a != b and y in (a, b, x)
                bad = not any(i != x and y in (i, x) for i in (a, b))
            else:
                given = live and cell(a, x, y, b) and z not in (x, y)
                bad = not ((a == b == z and x == y) or (a ^ x == b ^ y == z))
            count += given
            require(tuple((r >> word) & 1 for r in fields) == (given, bad), case.n)
        require(count > 0 and read(case.goal) == full, "nonvacuous implication")
        if case.n == "back":
            require(read(case.broken) ^ full == broken != 0, "missing triangle")
            print("failures without second triple", broken.bit_count())


def main(um, bridge, dk, folder):
    prove_laws(um, bridge, dk, folder, 4,
               lambda t: [Zigzag(t, name) for name in NAMES],
               readback, lambda cs: cs[0].broken)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
