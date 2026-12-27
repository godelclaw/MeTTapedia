"""Acyclic boundary repair, local colour rules for one deletion in reverse."""

from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


NAMES = ("edge", "interval", "opposites", "spare")


class Restore(Law):
    def __init__(self, terms, name):
        super().__init__(terms, name)
        require(len(terms.inputs) == 10, "ten inputs")
        a, b, p, q, x, y, h, k, i, j = range(2, 12)
        xor = self.xor

        def all_of(*bits):
            return -self.any([-v for v in bits])

        def same(u, v):
            return all_of(-xor(u[0], v[0]), -xor(u[1], v[1]))

        def change(u, d, flip):
            return tuple(xor(t, self.both(s, flip)) for t, s in zip(u, d))

        u, v, w, t = (a, b), (p, q), (x, y), (h, k)
        if name == "edge":
            # Use w as the difference. Equal colours and both members
            # of either colour pair must move together across this edge.
            diff = (xor(a, p), xor(b, q))
            first = self.any([x, y])
            guard = self.any([-xor(i, j), all_of(self.any(diff), -same(diff, w))])
            given = self.both(first, guard)
            bad = xor(same(u, v), same(change(u, w, i), change(v, w, j)))
            self.broken = terms.neg(terms.conjoin([self.sym(first), self.sym(bad)]))
        elif name == "interval":
            # The first four flags are one interval on a circle.
            given = all_of(xor(a, b), -all_of(xor(b, p), xor(p, q), xor(q, a)))
            bad = all_of(-xor(a, p), -xor(b, q))
        elif name == "opposites":
            # i,j are the two relative mask bits on opposite pairs.
            distinct = all_of(*(-same(l, r) for l, r in combinations((u, v, w, t), 2)))
            given = self.both(distinct, self.any([i, j]))
            d = (xor(a, x), xor(b, y))
            bad = all_of(-same(change(u, d, i), w), -same(change(v, d, j), t))
        else:
            given = self.any([same(u, w), same(v, t)])
            bad = all_of(*(self.any([same(s, c) for s in (u, v, w, t)])
                           for c in ((-1, -1), (-1, 1), (1, -1), (1, 1))))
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
            u, v, w, t = [(word >> d) & 3 for d in range(0, 8, 2)]
            i, j = (word >> 8) & 1, (word >> 9) & 1
            if case.n == "edge":
                given = w != 0 and (i == j or v not in (u, u ^ w))
                bad = (u == v) != ((u ^ (i*w)) == (v ^ (j*w)))
                if w and bad:
                    broken |= 1 << word
            elif case.n == "interval":
                marks = [(word >> d) & 1 for d in range(4)]
                given = (marks[0] != marks[1] and
                         sum(marks[d] != marks[d-1] for d in range(4)) == 2)
                bad = marks[:2] == marks[2:]
            elif case.n == "opposites":
                given = len({u, v, w, t}) == 4 and bool(i or j)
                d = u ^ w
                bad = u ^ (i*d) != w and v ^ (j*d) != t
            else:
                given = u == w or v == t
                bad = not set(range(4)).difference((u, v, w, t))
            count += given
            require(tuple((r >> word) & 1 for r in fields) == (given, bad), case.n)
        require(count > 0 and read(case.goal) == full, "nonvacuous implication")
        if case.n == "edge":
            require(read(case.broken) ^ full == broken != 0, "missing guard")
            print("failures without the component condition", broken.bit_count())


def main(um, bridge, dk, folder):
    prove_laws(um, bridge, dk, folder, 4,
               lambda t: [Restore(t, name) for name in NAMES],
               readback, lambda cs: cs[0].broken)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
