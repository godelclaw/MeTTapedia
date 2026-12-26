"""Two exact ways of filling an alternating six-corner word.

Six inputs are the freely chosen high bits. Four more are the
two trial centre colours, in low-bit-first order. The proof splits
on the low bit at the first centre and retains both trial colours.
"""

from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


class Alternating(Law):
    def __init__(self, terms, k):
        super().__init__(terms, ("even", "odd")[k])
        require(len(terms.inputs) == 10, "six high bits and two colours")
        top, bottom = (8, 9), (10, 11)
        row = tuple((1 if j % 2 else -1, j + 2) for j in range(6))

        def same(a, b):
            return -self.any(self.xor(x, y) for x, y in zip(a, b, strict=True))

        def agree(i, j):
            return same(row[i], row[j])

        def place(i, j):
            def other(t):
                return row[t][0], -row[t][1]
            return self.both(same(top, other(i)), same(bottom, other(j)))

        fill = -self.any([same(top, bottom)] + [same(top, x) for x in row[:4]] +
                         [same(bottom, x) for x in row[3:] + row[:1]])
        gate = (self.both(agree(0, 2), agree(3, 5)), self.both(agree(0, 4), agree(1, 3)))
        seats = (place(0, 3), place(3, 0))
        ans = [self.both(x, y) for x, y in zip(gate, seats, strict=True)]
        tests = (-top[0], top[0], fill, *gate, *seats, *ans)
        self.fields = [self.sym(i) for i in tests]
        self.failures = [self.sym(self.xor(fill, a)) for a in ans]
        self.finish([tests[k], self.xor(fill, ans[k])])
        if k:
            # A different available colour at the lower centre can be essential.
            bad = self.xor(fill, self.both(gate[1], seats[0]))
            self.broken = terms.neg(terms.conjoin([self.sym(tests[k]), self.sym(bad)]))


def readback(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    first, second = cases
    require(first.fields == second.fields and first.failures == second.failures,
            "shared boundary")
    for i, case in enumerate(cases):
        require(parts(neg(case.goal)) == (case.fields[i], case.failures[i]), "parity law")
    legal, wrong = parts(neg(second.broken))
    require(legal == first.fields[1], "same orientation")
    fields = list(map(read, first.fields + first.failures + [wrong]))
    for word in range(1024):
        row = tuple((i % 2) + 2*((word >> i) & 1) for i in range(6))
        a, b = (word >> 6) & 3, word >> 8
        fill = a != b and a not in row[:4] and b not in row[3:] + row[:1]
        s = row[0] == row[2] and row[3] == row[5]
        t = row[0] == row[4] and row[1] == row[3]
        e = (a, b) == (row[0] ^ 2, row[3] ^ 2)
        f = (a, b) == (row[3] ^ 2, row[0] ^ 2)
        expected = [a % 2 == 0, a % 2 == 1, fill, s, t, e, f, s and e, t and f,
                    fill != (s and e), fill != (t and f), fill != (t and e)]
        require([(v >> word) & 1 for v in fields] == expected, "ordered centre choices")
    require(all(read(s.goal) == full for s in cases), "both orientations")
    require((read(second.broken) ^ full).bit_count() == 16, "wrong orientation")


def main(um, bridge, dk, folder):
    prove_laws(um, bridge, dk, folder, 4,
               lambda t: [Alternating(t, k) for k in range(2)], readback, lambda cs: cs[1].broken)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
