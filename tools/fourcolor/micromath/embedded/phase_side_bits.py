"""Side bits on a pentagon and the two palettes at a triangle.

Use ten input bits. For the circle these are five membership bits,
then five first colours. For the triangle the first three of each
are used. Only adjacent first-part faces need distinct first bits
on the circle. An unassigned pair gets opposite side bits.
"""

from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


PAIRS = tuple(combinations(range(5), 2))


class Palette(Law):
    def __init__(self, terms, circle):
        super().__init__(terms, "pentagon" if circle else "triangle")
        require(len(terms.inputs) == 10, "two five-bit words")
        member = tuple(range(2, 7))
        bit = tuple(range(7, 12))

        def missing(i, j):
            return self.both(-member[i], -member[j])

        if circle:
            violations = [self.both(self.both(member[i-1], member[i]),
                                    -self.xor(bit[i-1], bit[i])) for i in range(5)]
            cover = -self.any(missing(i-1, i) for i in range(5))
            given = self.both(cover, -self.any(violations))
            mark = [self.xor(bit[i-1], bit[(i+1) % 5]) for i in range(5)]
            bad = self.any(self.both(missing(i, j), -self.xor(mark[i], mark[j]))
                           for i, j in PAIRS)
            # Omit the properness of the pair at 3 and 4.
            weak = self.both(cover, -self.any(violations[:4]))
            self.broken = terms.neg(terms.conjoin([self.sym(weak), self.sym(bad)]))
        else:
            given = -self.any(-self.any([self.xor(member[i], member[j]),
                                         self.xor(bit[i], bit[j])])
                              for i, j in combinations(range(3), 2))
            bad = self.any([-self.any(member[:3]), -self.any(-m for m in member[:3])])
        self.fields = list(map(self.sym, (given, bad)))
        self.finish([given, bad])


def readback(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    require(tuple(s.n for s in cases) == ("pentagon", "triangle"), "case order")
    for k, case in enumerate(cases):
        require(parts(neg(case.goal)) == tuple(case.fields), "claim")
        fields = list(map(read, case.fields))
        broken = 0
        for word in range(1024):
            part = [(word >> i) & 1 for i in range(5)]
            ink = [(word >> (5+i)) & 1 for i in range(5)]
            if k == 0:
                flaws = {i for i in range(5) if part[i-1] and part[i] and ink[i-1] == ink[i]}
                cover = all(part[i-1] + part[i] >= 1 for i in range(5))
                given = cover and not flaws
                marks = [ink[i-1] != ink[(i+1) % 5] for i in range(5) if not part[i]]
                bad = len(set(marks)) < len(marks)
                if bad and cover and flaws <= {4}:
                    broken |= 1 << word
            else:
                given = len(set(zip(ink[:3], part[:3], strict=True))) == 3
                bad = len(set(part[:3])) == 1
            require(tuple((v >> word) & 1 for v in fields) == (given, bad), "palette")
        require(read(case.goal) == full, "valid implication")
        if k == 0:
            require(read(case.broken) ^ full == broken != 0, "missing adjacency")
            print("failures without the last adjacency", broken.bit_count())


def main(um, bridge, dk, folder):
    prove_laws(um, bridge, dk, folder, 4,
               lambda t: [Palette(t, True), Palette(t, False)],
               readback, lambda cs: cs[0].broken)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
