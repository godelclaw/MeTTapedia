"""Two overlapping parts of a disk with six boundary corners.

Each field has six free high bits. Four more bits are the ordered
trial centres. The first two implications give unique fillings if
the crossing pairs disagree. The last checks the pasted equality
pattern with the first centre in the even palette.
"""

from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


PROFILES = ("010001", "110101", "010101")


class Corners(Law):
    def __init__(self, terms, k):
        super().__init__(terms, ("first", "second", "paste")[k])
        require(len(terms.inputs) == 10, "six high bits and two colours")
        top, bottom = (8, 9), (10, 11)
        row = tuple((1 if x == "1" else -1, j + 2) for j, x in enumerate(PROFILES[k]))

        def same(a, b):
            return -self.any(self.xor(x, y) for x, y in zip(a, b, strict=True))

        def agree(i, j):
            return same(row[i], row[j])

        if k < 2:
            i, j, s, t = ((0, 2, 5, 1), (3, 5, 4, 2))[k]
            given = -self.any([agree(i, j), agree(s, t)] +
                              [agree(x, (x + 1) % 6) for x in range(6)])
            x, y = row[s], row[t]
        else:
            given = self.both(-top[0], self.both(agree(0, 2), agree(3, 5)))
            x, y = (-1, -row[0][1]), (1, -row[3][1])
        fill = -self.any([same(top, bottom)] + [same(top, a) for a in row[:4]] +
                         [same(bottom, a) for a in row[3:] + row[:1]])
        pair = self.both(same(top, x), same(bottom, y))
        bad = self.xor(fill, pair)
        self.fields = list(map(self.sym, (given, bad, fill, pair)))
        self.finish([given, bad])
        if k == 0:
            swapped = self.both(same(top, y), same(bottom, x))
            wrong = self.xor(fill, swapped)
            self.broken = terms.neg(terms.conjoin([self.sym(given), self.sym(wrong)]))


def readback(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    require(tuple(s.n for s in cases) == ("first", "second", "paste"), "case order")
    for k, case in enumerate(cases):
        require(parts(neg(case.goal)) == tuple(case.fields[:2]), "claim")
        fields = list(map(read, case.fields))
        for word in range(1024):
            u = tuple(int(x) + 2 * ((word >> i) & 1)
                      for i, x in enumerate(PROFILES[k]))
            a, b = (word >> 6) & 3, word >> 8
            fill = a != b and a not in u[:4] and b not in u[3:] + u[:1]
            rim = all(u[i - 1] != u[i] for i in range(6))
            if k == 0:
                given = rim and u[0] != u[2] and u[1] != u[5]
                expected = u[5], u[1]
            elif k == 1:
                given = rim and u[3] != u[5] and u[2] != u[4]
                expected = u[4], u[2]
            else:
                given = a % 2 == 0 and u[0] == u[2] and u[3] == u[5]
                expected = u[0] ^ 2, u[3] ^ 2
            pair = (a, b) == expected
            require(tuple((v >> word) & 1 for v in fields) ==
                    (given, fill != pair, fill, pair), "ordered centres")
        require(fields[0].bit_count() == (64, 64, 128)[k], "nonempty premises")
        require(read(case.goal) == full, "valid implication")
    require((read(cases[0].broken) ^ full).bit_count() == 8, "wrong centre order")


def main(um, bridge, dk, folder):
    prove_laws(um, bridge, dk, folder, 4,
               lambda t: [Corners(t, k) for k in range(3)],
               readback, lambda cs: cs[0].broken)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
