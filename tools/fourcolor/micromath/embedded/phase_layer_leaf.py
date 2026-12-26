"""Fill the two centres after changing one boundary leaf.

Six high bits and two ordered centre colours are the input.
The changed leaf takes the partner of the aligned triple.
The other two members of its own triple remain unrestricted.
"""

from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


LEAVES = (1, 2, 4, 5)


class Leaf(Law):
    def __init__(self, terms, k):
        super().__init__(terms, f"leaf{k}")
        self.k = k
        require(len(terms.inputs) == 10, "six high bits and two centre colours")
        top, bottom = (8, 9), (10, 11)
        row = tuple((1 if j % 2 ^ (j == k) else -1, j + 2) for j in range(6))
        root = 3 if k % 2 else 0
        triple = [j for j in range(6) if j % 2 != k % 2]

        def same(a, b):
            return -self.any(self.xor(x, y) for x, y in zip(a, b, strict=True))

        common = -self.any(same(row[i], row[k]) for i in triple)
        fill = -self.any([same(top, bottom)] + [same(top, x) for x in row[:4]] +
                         [same(bottom, x) for x in row[3:] + row[:1]])
        partner = row[root][0], -row[root][1]
        a, b = (partner, row[k]) if k < 3 else (row[k], partner)
        seats = self.both(same(top, a), same(bottom, b))
        bad = self.xor(fill, seats)
        self.fields = list(map(self.sym, (common, bad, fill, seats)))
        self.finish([common, bad])
        if k == 1:
            wrong = self.xor(fill, self.both(same(top, b), same(bottom, a)))
            self.broken = terms.neg(terms.conjoin([self.sym(common), self.sym(wrong)]))


def readback(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    for k, case in zip(LEAVES, cases, strict=True):
        require(k == case.k and parts(neg(case.goal)) == tuple(case.fields[:2]),
                "changed position and goal")
        got = list(map(read, case.fields))
        for word in range(1024):
            row = tuple((j % 2) ^ (j == k) ^ (2*((word >> j) & 1)) for j in range(6))
            top, bottom = (word >> 6) & 3, word >> 8
            valid = top != bottom and top not in row[:4] and bottom not in row[3:] + row[:1]
            triple = {row[j] for j in range(6) if (j-k) % 2}
            aligned = triple == {row[k] ^ 2}
            chosen = (row[3*(k % 2)] ^ 2, row[k])
            seats = (top, bottom) == (chosen if k < 3 else chosen[::-1])
            require(tuple((v >> word) & 1 for v in got) ==
                    (aligned, valid != seats, valid, seats), "colour choices")
        require((got[0] & got[2]).bit_count() == 8 and read(case.goal) == full,
                "one possible pair for each aligned boundary")
    require((read(cases[0].broken) ^ full).bit_count() == 16, "swapped centre colours")


def main(um, bridge, dk, folder):
    prove_laws(um, bridge, dk, folder, 4,
               lambda t: [Leaf(t, k) for k in LEAVES], readback, lambda cs: cs[0].broken)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
