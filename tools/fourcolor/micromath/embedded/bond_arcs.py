"""One final component in a two-round repair at a repeated three-colour rim."""

from argparse import ArgumentParser
from itertools import permutations
from pathlib import Path

from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from rim_floor import Rim


class Bond(Rim):
    def __init__(self, terms, need):
        super().__init__(terms, "need" if need else "enough")
        m = range(2, 8)
        y = (8, 9, -9, 10, 11, -11)
        # The old cut 011011 is unchanged in the first round.
        # The last mask changes only the low bit.
        lo = [self.xor(m[i], y[i] if i in (0, 3) else -y[i]) for i in range(6)]
        proper = self.all_of(self.any([self.xor(lo[i], lo[i-1]), self.xor(y[i], y[i-1])])
                             for i in range(6))
        one_pair = self.any([self.all_of(self.any([-m[i], sign * y[i]]) for i in range(6))
                             for sign in (-1, 1)])

        def avoid(i, colour):
            return self.any([-lo[i] if colour & 1 else lo[i], -y[i] if colour & 2 else y[i]])

        free = [[self.all_of(avoid((j+k) % 6, c) for k in range(3)) for c in range(4)]
                for j in (0, 2, 4)]
        fill = self.any([self.all_of([free[0][i], free[1][j], free[2][k]])
                         for i, j, k in permutations(range(4), 3)])

        a, b, c = [self.xor(y[i], y[0]) for i in (1, 3, 4)]

        def split(i, j):
            return self.xor(m[i], m[j])

        row = self.any([self.all_of([-a, -b, c, split(2, 4)]),
                        self.all_of([-a, b, -c, split(2, 5)]),
                        self.all_of([a, -b, -c, split(0, 3)]),
                        self.all_of([a, b, c, split(1, 4)]),
                        self.all_of([a, b, -c, self.any([split(0, 2), split(2, 4),
                                                        split(1, 5)])])])
        if need:
            guard, bad = self.both(proper, fill), -row
            weak = fill
        else:
            guard, bad = self.all_of([proper, one_pair, row]), -fill
            weak = row
        self.control = terms.neg(self.sym(self.both(weak, bad)))
        self.finish([guard, bad])


def obligations(code):
    mask = [(code >> i) & 1 for i in range(6)]
    a, b, c, d = (code >> 6 >> i & 1 for i in range(4))
    q = (3*a, 1+b, 2-b, 3*c, 1+d, 2-d)
    w = tuple(x ^ k for x, k in zip(q, mask, strict=True))
    proper = all(w[i] != w[i-1] for i in range(6))
    one_pair = len({v >> 1 for v, m in zip(q, mask, strict=True) if m}) <= 1
    allowed = [set(range(4)).difference((w+w)[i:i+3]) for i in (0, 2, 4)]
    fill = (all(allowed) and len(set.union(*allowed)) >= 3 and
            all(len(allowed[i] | allowed[i-1]) >= 2 for i in range(3)))
    bits = "".join(str((x >> 1) ^ a) for x in q)
    pairs = {"001010": [(2, 4)], "001101": [(2, 5)], "010001": [(0, 3)],
             "010110": [(1, 4)], "010101": [(0, 2), (2, 4), (1, 5)]}
    row = any(mask[i] != mask[j] for i, j in pairs.get(bits, []))
    yield proper and fill, not row
    yield proper and one_pair and row, not fill


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    expected = [[0, 0] for _ in cases]
    for code in range(1 << 10):
        for row, pair in zip(expected, obligations(code), strict=True):
            for i, value in enumerate(pair):
                row[i] |= value << code
    for case, (legal, bad) in zip(cases, expected, strict=True):
        x, y = parts(neg(case.goal))
        require(read(x) == legal and read(y) == bad, case.n + " statement")
        require(read(case.goal) == full, case.n + " implication")
        require(read(case.control) != full, case.n + " omitted condition")


def main(um, bridge, dk, folder):
    def cases(terms):
        return [Bond(terms, True), Bond(terms, False)]

    prove_laws(um, bridge, dk, folder, 4, cases, inspect, lambda laws: laws[1].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
