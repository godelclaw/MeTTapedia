"""A three-path obstruction at a paired five-six contact."""

from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


# Sites u,j,b,k,v,z,w. Normalize u to 0, z to 1 and w to 2.
ROW = (0, 2, 1, 2, 0, 1, 2)
FIVE = (0, 4, 5, 6)
SIX = (0, 1, 2, 3, 4)


class Contact(Law):
    def __init__(self, terms, d):
        super().__init__(terms, f"split{d}")
        self.delta = d
        require(len(terms.inputs) == 10, "six switches and two trial colours")
        # A global translation by d complements all switches and preserves
        # properness. Choose the representative leaving the first site fixed.
        switches = [-1, *range(2, 8)]
        a, y = (8, 9), (10, 11)

        def colour(x, t):
            return tuple((-1 if x & b else 1) * (t if d & b else -1) for b in (1, 2))

        def different(s, t):
            return self.any([self.xor(i, j) for i, j in zip(s, t, strict=True)])

        def agree(i, j):
            return -self.xor(switches[i], switches[j])

        rim = [colour(x, t) for x, t in zip(ROW, switches, strict=True)]
        tests = []
        if d == 1:
            tests = [self.any([agree(2, 0), agree(2, 4)]), self.any([agree(6, 1), agree(6, 3)])]
        elif d == 2:
            tests = [agree(2, 5)]
        tests.extend(different(rim[i-1], c) for i, c in enumerate(rim))
        tests.append(different(a, y))
        tests.extend(different(a, rim[i]) for i in FIVE)
        tests.extend(different(y, rim[i]) for i in SIX)
        self.finish(tests)
        self.weaker = terms.neg(terms.conjoin([self.sym(t) for t in tests[1:]]))


def expected(d, bits):
    flip = [(bits << 1) >> i & 1 for i in range(7)]
    a, y = bits >> 6 & 3, bits >> 8 & 3
    r = [x ^ (d * f) for x, f in zip(ROW, flip, strict=True)]
    u, j, b, k, v, z, w = flip
    links = {1: [b in (u, v), w in (j, k)], 2: [b == z], 3: []}
    return (links[d] + [r[i-1] != x for i, x in enumerate(r)] + [a != y]
            + [a != r[i] for i in (0, 4, 5, 6)] + [y != x for x in r[:5]])


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases)

    def inputs(t, n):
        if n == 1:
            return [read(t)]
        a, b = parts(t)
        return inputs(a, (n+1)//2) + inputs(b, n//2)

    for law in cases:
        fields = inputs(neg(law.goal), len(law.constraints))
        for assignment in range(1024):
            actual = [(mask >> assignment) & 1 for mask in fields]
            require(actual == expected(law.delta, assignment), "serialized premises")
        require(read(law.goal) == full, law.n)
    for law in cases[:2]:
        require(read(law.weaker) != full, "dropping a path must allow a filling")


def main(um, bridge, dk, folder):
    prove_laws(um, bridge, dk, folder, 4, lambda terms: [Contact(terms, d) for d in (1, 2, 3)],
               inspect, lambda cases: cases[0].weaker)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
