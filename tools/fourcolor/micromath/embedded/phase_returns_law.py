"""Two alternating paths with their third matching held fixed.

Rotate the two gaps to 0 and 2. Record the other ends of their paths
with five bits per end. A path between the gaps finishes immediately.
For disjoint paths the two single switches constrain the choices.
Switching both as well determines them uniquely.
"""

from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


class Return(Law):
    def __init__(self, terms, k):
        super().__init__(terms, ("single", "together")[k])
        require(len(terms.inputs) == 10, "two ends")
        a = dict(zip([1, 2, 3, 4, 5], range(2, 7), strict=True))
        b = dict(zip([0, 1, 3, 4, 5], range(7, 12), strict=True))

        def all_of(bits):
            return -self.any([-i for i in bits])

        def one(f):
            return self.both(self.any(list(f.values())),
                             -self.any([self.both(x, y) for x, y in combinations(f.values(), 2)]))

        disjoint = all_of([one(a), one(b), -a[2], -b[0]] +
                          [-self.both(a[i], b[i]) for i in (1, 3, 4, 5)])
        alone = all_of([disjoint, -a[1], -a[3], -b[1], -b[5]])
        narrow = self.both(self.any([a[4], a[5]]), self.any([b[3], b[4]]))
        both = -self.any([self.both(x, y) for i, x in a.items() for j, y in b.items()
                          if (i - j) % 6 in (1, 5)])
        tests = self.both(alone, both)
        forced = self.both(a[5], b[3])
        self.fields = [self.sym(i) for i in (disjoint, alone, narrow, both, tests, forced)]
        if k == 0:
            self.finish([alone, -narrow])
        else:
            self.finish([tests, -forced])
            self.broken = terms.neg(terms.conjoin([self.sym(alone), self.sym(-forced)]))


def readback(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    first, second = cases
    require(first.fields == second.fields, "matching paths")
    _, alone, narrow, _, tests, forced = first.fields
    for target, p, q in [(first.goal, alone, narrow), (second.goal, tests, forced),
                         (second.broken, alone, forced)]:
        a, b = parts(neg(target))
        require(a == p and neg(b) == q, "path implication")
    vectors = list(map(read, first.fields))
    for word in range(1024):
        x = {i for i in range(1, 6) if word & (1 << (i-1))}
        y = {i for t, i in enumerate((0, 1, 3, 4, 5)) if word & (32 << t)}
        legal = len(x) == len(y) == 1 and len(x | y | {0, 2}) == 4

        def apart(u, v):
            return all(abs(i-j) not in (1, 5) for i in u for j in v)

        separate = legal and apart(x, {2}) and apart(y, {0})
        joint = apart(x, y)
        expected = [legal, separate, bool(x & {4, 5}) and bool(y & {3, 4}),
                    joint, separate and joint, 5 in x and 3 in y]
        require([(v >> word) & 1 for v in vectors] == expected, "path endpoints")
    require(all(read(s.goal) == full for s in cases), "return laws")
    require((read(second.broken) ^ full).bit_count() == 2, "two excluded pairs")
    print("disjoint, single tests, joint tests", *(vectors[i].bit_count() for i in (0, 1, 4)))


def main(um, bridge, dk, folder):
    prove_laws(um, bridge, dk, folder, 4,
               lambda t: [Return(t, k) for k in range(2)], readback, lambda cs: cs[1].broken)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
