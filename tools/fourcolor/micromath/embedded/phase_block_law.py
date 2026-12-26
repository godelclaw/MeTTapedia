"""Two cuts of an intact column force one entry in every crossing.

On one column the five bits are incoming P, A, Q, outgoing P and
internal A-B. Dropping the matched P-A pair from the far shore
changes the cut triple from (P,A,Q) to (outgoing P,A-B,Q).
Two successive columns would demand two new partners at one Q.
"""

from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


class Column(Law):
    def __init__(self, terms, k):
        super().__init__(terms, ("entry", "adjacent")[k])
        require(len(terms.inputs) == 10, "two five-bit columns")

        def two(a, b, q):
            return self.any([self.both(a, b), self.both(a, q), self.both(b, q)])

        def passage(a, b, q, d, e):
            return self.both(self.both(two(a, b, q), two(d, e, q)),
                             self.both(-self.both(a, d), -self.both(b, e)))

        first = passage(2, 3, 4, 5, 6)
        second = passage(7, 8, 9, 10, 11)
        unique = -self.both(4, 9)
        self.fields = [self.sym(i) for i in [first, second, unique]]
        if k == 0:
            self.finish([first, -4])
        else:
            self.finish([first, second, unique])
            self.broken = terms.neg(terms.conjoin(self.fields[:2]))


def readback(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    first, second = cases
    require(first.fields == second.fields, "one pair of columns")
    a, b, c = first.fields
    p, q = parts(neg(first.goal))
    require(p == a and neg(q) == list(first.terms.inputs.values())[2], "forced Q")
    left, right = parts(neg(second.goal))
    require(parts(left) == (a, b) and right == c, "same shared Q")
    require(neg(second.broken) == left, "missing uniqueness")
    vectors = list(map(read, first.fields))

    def condition(u, v, t, x, y):
        return u+v+t >= 2 and x+y+t >= 2 and u+x <= 1 and v+y <= 1

    for word in range(1024):
        row = [(word >> i) & 1 for i in range(10)]
        expect = [condition(*row[:5]), condition(*row[5:]), row[2]+row[7] <= 1]
        require([(v >> word) & 1 for v in vectors] == expect, "cut and mate conditions")
    require(all(read(s.goal) == full for s in cases), "column laws")
    require(read(second.broken) != full, "shared vertex is essential")
    print("spurious double passages without uniqueness",
          (read(second.broken) ^ full).bit_count())


def main(um, bridge, dk, folder):
    prove_laws(um, bridge, dk, folder, 4,
               lambda t: [Column(t, k) for k in (0, 1)], readback, lambda cs: cs[1].broken)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
