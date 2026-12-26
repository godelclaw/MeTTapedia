"""An exchange at either end of the same six-corner word.

Two bits translate the whole palette. The other inputs are the
starting side, three bits for the return and two trial centre colours.
The first law identifies the boundary after a return to 1. The
second reads the entire relation on the two centres after any
admissible return, including uniqueness whenever they can be filled.
"""

from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


class Chamber(Law):
    def __init__(self, terms, k):
        super().__init__(terms, ("return", "fill")[k])
        require(len(terms.inputs) == 10, "side, endpoint, two centres, translation")
        side = 2
        endpoint = (3, 4, 5)
        top, bottom = (6, 7), (8, 9)
        translation = (10, 11)

        def literal(n, width=2):
            return tuple(1 if n & (1 << j) else -1 for j in range(width))

        def same(a, b):
            return -self.any(self.xor(x, y) for x, y in zip(a, b, strict=True))

        def shift(a):
            return tuple(self.xor(x, y) for x, y in zip(a, translation, strict=True))

        returns = [same(endpoint, literal(j, 3)) for j in range(6)]
        legal = self.any(returns[1::2])
        row = []
        for i, (x, y) in enumerate(zip((0, 1, 2, 1, 2, 3), (0, 3, 0, 1, 2, 3), strict=True)):
            before = [self.any([self.both(-side, a), self.both(side, b)])
                      for a, b in zip(literal(x), literal(y))]
            # Compare the predicates
            # "corner at most the start" and "corner at most the return".
            if i == 0:
                switched = -1
            else:
                switched = self.xor(-self.any(returns[:i]), side if i <= 2 else -1)
            row.append(shift((before[0], self.xor(before[1], switched))))

        wanted = [shift(literal(x)) for x in (0, 3, 2, 1, 2, 3)]
        arrived = -self.any(-same(x, y) for x, y in zip(row, wanted))
        blocked = self.any([same(top, bottom)] + [same(top, x) for x in row[:4]] +
                           [same(bottom, x) for x in row[3:] + row[:1]])

        def choice(x, y):
            return self.both(same(top, shift(literal(x))), same(bottom, shift(literal(y))))

        answer = self.any([self.both(returns[3], choice(2, 1)),
                           self.both(returns[5], choice(1, 2))])
        tests = (legal, returns[1], arrived, -blocked, answer)
        self.fields = [self.sym(i) for i in tests + tuple(bit for c in row for bit in c)]
        self.failures = [self.sym(self.xor(a, b)) for a, b in ((returns[1], arrived),
                                                               (-blocked, answer))]
        self.finish([legal, self.xor(*tests[1+2*k:3+2*k])])
        if k:
            wrong = self.xor(-blocked, self.both(returns[3], choice(2, 1)))
            self.broken = terms.neg(terms.conjoin([self.sym(legal), self.sym(wrong)]))


def readback(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    first, second = cases
    require(first.fields == second.fields and first.failures == second.failures,
            "shared boundary")
    for i, case in enumerate(cases):
        require(parts(neg(case.goal)) == (case.fields[0], case.failures[i]), "law")
    legal, wrong = parts(neg(second.broken))
    require(legal == first.fields[0], "same admissible returns")
    fields = list(map(read, first.fields + first.failures + [wrong]))
    for word in range(1024):
        side, j = word & 1, (word >> 1) & 7
        a, b, t = [(word >> i) & 3 for i in (4, 6, 8)]
        start = 2*side
        seed = ((0, 1, 2, 1, 2, 3), (0, 3, 0, 1, 2, 3))[side]
        row = [x ^ t ^ (2 if min(start, j) < i <= max(start, j) else 0)
               for i, x in enumerate(seed)]
        meet = row == [x ^ t for x in (0, 3, 2, 1, 2, 3)]
        fill = a != b and a not in row[:4] and b not in row[3:] + row[:1]
        answer = (j, a ^ t, b ^ t) in ((3, 2, 1), (5, 1, 2))
        bits = [(x >> k) & 1 for x in row for k in (0, 1)]
        expected = [j in (1, 3, 5), j == 1, meet, fill, answer, *bits,
                    (j == 1) != meet, fill != answer, fill != (answer and j == 3)]
        require([(v >> word) & 1 for v in fields] == expected, "two-centre relation")
    require(all(read(s.goal) == full for s in cases), "return and fill")
    require((read(second.broken) ^ full).bit_count() == 8, "omitted return to 5")


def main(um, bridge, dk, folder):
    prove_laws(um, bridge, dk, folder, 4,
               lambda t: [Chamber(t, k) for k in range(2)], readback, lambda cs: cs[1].broken)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
