"""Common gates on a four-edge return and two complementary pairs of responses."""

from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


NAMES = ("variation", "locked", "meet", "turn")


class Shore(Law):
    def __init__(self, terms, name):
        super().__init__(terms, name)
        require(len(terms.inputs) == 10, "common interface")
        left, right = range(2, 6), range(6, 10)

        def all_of(bits):
            return -self.any([-i for i in bits])

        def many(bits, n):
            return self.any([all_of(sub) for sub in combinations(bits, n)])

        if name == "variation":
            # Taking unions over all matching choices matters. A single
            # pairing can offer only two gates on a shore.
            base = self.both(many(left, 2), many(right, 2))
            given = self.both(base, self.any([many(left, 3), many(right, 3)]))
            bad = -self.any([self.both(i, j) for i, j in zip(left, right, strict=True)])
            self.broken = terms.neg(terms.conjoin([self.sym(base), self.sym(bad)]))
        elif name == "locked":
            separate = -self.any([self.both(i, j) for i, j in zip(left, right, strict=True)])
            given = all_of([many(left, 2), many(right, 2), separate])
            bad = -all_of([self.xor(i, j) for i, j in zip(left, right, strict=True)])
        elif name == "meet":
            # Parity on a union of components. A common edge has both ends
            # in that union or neither.
            x, y, i, j = left
            given = all_of([-self.xor(x, i), -self.xor(y, j), -self.xor(i, j)])
            bad = self.xor(x, y)
        else:
            # At a live column the ring edge between the input and output
            # has colour B. The two other colours alternate along the arc.
            i, j, k, _ = left
            given = self.both(self.xor(i, j), self.xor(j, k))
            bad = self.xor(i, k)
        self.fields = list(map(self.sym, (given, bad)))
        self.finish([given, bad])


def readback(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    require(tuple(s.n for s in cases) == NAMES, "law order")
    for case in cases:
        require(parts(neg(case.goal)) == tuple(case.fields), "statement shape")
        fields = list(map(read, case.fields))
        broken = count = 0
        for word in range(1024):
            a, b = word & 15, (word >> 4) & 15
            x, y, i, j = [(a >> k) & 1 for k in range(4)]
            base = min(a.bit_count(), b.bit_count()) >= 2
            if case.n == "variation":
                given = base and a.bit_count() + b.bit_count() > 4
                bad = a & b == 0
                if base and bad:
                    broken |= 1 << word
            elif case.n == "locked":
                given, bad = base and a & b == 0, a ^ b != 15
            elif case.n == "meet":
                given, bad = x == y == i == j, x != y
            else:
                given, bad = x != y != i, x != i
            count += given
            require(tuple((r >> word) & 1 for r in fields) == (given, bad), case.n)
        require(count > 0 and read(case.goal) == full, "nonvacuous implication")
        if case.n == "variation":
            require(read(case.broken) ^ full == broken != 0, "missing third gate")
            print("disjoint pairs with two spare bits", broken.bit_count())


def main(um, bridge, dk, folder):
    prove_laws(um, bridge, dk, folder, 4,
               lambda t: [Shore(t, name) for name in NAMES],
               readback, lambda cs: cs[0].broken)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
