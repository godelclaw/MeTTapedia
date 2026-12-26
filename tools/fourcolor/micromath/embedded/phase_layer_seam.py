"""Directed mixing of two proper fields and a step on a stable path.

One challenge checks the exact two-way selection rule on an edge.
The second follows a requirement through a stable middle vertex.
"""

from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


class Seam(Law):
    def __init__(self, terms, name):
        super().__init__(terms, name)
        require(len(terms.inputs) == 10, "five two-bit words")
        p, q, r, s, t = [(i, i+1) for i in range(2, 12, 2)]

        def same(a, b):
            return -self.any(self.xor(x, y) for x, y in zip(a, b, strict=True))

        def choose(k, a, b):
            return tuple(self.any([self.both(-k, x), self.both(k, y)])
                         for x, y in zip(a, b, strict=True))

        if name == "edge":
            # p,q at the first site, r,s at the second, two selectors.
            x, y = t
            given = self.both(-same(p, r), -same(q, s))
            forward = self.both(same(q, r), self.both(x, -y))
            backward = self.both(same(s, p), self.both(y, -x))
            conflict = same(choose(x, p, q), choose(y, r, s))
            bad = self.xor(conflict, self.any([forward, backward]))
            fields = (given, bad, forward, backward, conflict)
            wrong = self.xor(conflict, forward)
            self.broken = terms.neg(terms.conjoin([self.sym(given), self.sym(wrong)]))
        else:
            # q sends a requirement to r. At that site s sends one to t.
            stable = -self.xor(r[0], s[0])
            given = -self.any([same(p, r), same(q, s), -same(q, r), -same(s, t), -stable])
            partner = same(t, (q[0], -q[1]))
            shifted = same(q, (r[0], -r[1]))
            bad = self.any([-partner, shifted])
            fields = (given, bad, partner, shifted)
        self.fields = list(map(self.sym, fields))
        self.finish([given, bad])


def readback(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    first, second = cases
    require((first.n, second.n) == ("edge", "step"), "case order")
    for case in cases:
        require(parts(neg(case.goal)) == tuple(case.fields[:2]), "goal")
        got = list(map(read, case.fields))
        for word in range(1024):
            p, q, r, s, t = ((word >> i) & 3 for i in range(0, 10, 2))
            if case is first:
                a, b = t & 1, t >> 1
                conflict = (p, q)[a] == (r, s)[b]
                f, g = (q == r and t == 1), (s == p and t == 2)
                expected = (p != r and q != s, conflict != (f or g), f, g, conflict)
            else:
                premise = p != r and q != s and q == r and s == t and (r ^ s) % 2 == 0
                expected = (premise, t != q ^ 2 or q == r ^ 2, t == q ^ 2, q == r ^ 2)
            require(tuple((v >> word) & 1 for v in got) == expected, "edge semantics")
        count = 576 if case is first else 12
        require(got[0].bit_count() == count and read(case.goal) == full, "premise count")
    require((read(first.broken) ^ full).bit_count() == 36, "missing reverse requirement")


def main(um, bridge, dk, folder):
    prove_laws(um, bridge, dk, folder, 4,
               lambda t: [Seam(t, n) for n in ("edge", "step")],
               readback, lambda cs: cs[0].broken)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
