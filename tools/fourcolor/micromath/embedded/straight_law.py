"""Finite colour identities for paired sides of a straight row."""

from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


NAMES = ("carry", "spread", "alternate", "even", "fourth", "exchange")


class Step(Law):
    def __init__(self, terms, name):
        super().__init__(terms, name)
        require(len(terms.inputs) == 10, "five two-bit colours")
        a, b, x, y, z = [(i, i+1) for i in range(2, 12, 2)]

        def plus(s, t):
            return self.xor(s[0], t[0]), self.xor(s[1], t[1])

        def diff(s, t):
            return self.any(plus(s, t))

        def inside(t):
            return self.any([-diff(t, a), -diff(t, b)])

        if name == "carry":
            # a = old row colour, b and x = consecutive side colours, y = trial
            side = self.both(diff(y, b), diff(y, x))
            live = self.both(side, diff(y, a))
            forced = -diff(plus(y, x), plus(a, b))
            split = -diff(a, x)
            bad = [diff(a, b), diff(b, x),
                   self.xor(live, self.any([self.both(split, side), self.both(-split, forced)]))]
        elif name == "spread":
            # a,b are two reachable colours. Test both against the same trial.
            free = self.both(diff(z, x), diff(z, y))
            live = self.any([self.both(free, diff(z, t)) for t in (a, b)])
            bad = [diff(a, b), self.xor(live, free)]
        elif name == "alternate":
            bad = [diff(a, b), diff(x, y), diff(plus(x, y), plus(a, b)),
                   -self.xor(inside(x), inside(y))]
        elif name == "even":
            bad = [diff(a, b), diff(a, y), diff(b, y), inside(x), -diff(plus(a, b), plus(y, x))]
        elif name == "fourth":
            bad = [diff(s, t) for s, t in combinations((a, b, y, z), 2)]
            bad += [-diff(plus(y, x), plus(a, b)), diff(x, z)]
        else:
            bad = [diff(a, b), -self.xor(inside(x), inside(y)), diff(x, y),
                   diff(plus(x, y), plus(a, b))]
        self.finish(bad)
        self.weaker = terms.neg(terms.conjoin([self.sym(t) for t in bad[1:]]))


def expected(name, a, b, x, y, z):
    if name == "carry":
        allowed = set(range(4)) - {a, b, x}
        proposed = set(range(4)) - {b, x} if a == x else {a ^ b ^ x}
        return [a != b, b != x, (y in allowed) != (y in proposed)]
    if name == "spread":
        allowed = set(range(4)) - {x, y}
        after = (allowed - {a}) | (allowed - {b})
        return [a != b, (z in allowed) != (z in after)]
    if name == "alternate":
        return [a != b, x != y, x ^ y != a ^ b, (x in (a, b)) == (y in (a, b))]
    if name == "even":
        return [a != b, a != y, b != y, x in (a, b), a ^ b == y ^ x]
    if name == "fourth":
        different = [s != t for s, t in combinations((a, b, y, z), 2)]
        return different + [y ^ x == a ^ b, x != z]
    return [a != b, (x in (a, b)) == (y in (a, b)), x != y, x ^ y != a ^ b]


def readback(raw, cases):
    read, neg, parts, full = decode(raw, cases)

    def inputs(t, n):
        if n == 1:
            return [read(t)]
        a, b = parts(t)
        return inputs(a, (n+1)//2) + inputs(b, n//2)

    for law in cases:
        fields = inputs(neg(law.goal), len(law.constraints))
        for assignment in range(1024):
            colours = [(assignment >> i) & 3 for i in range(0, 10, 2)]
            have = [(mask >> assignment) & 1 for mask in fields]
            require(have == expected(law.n, *colours), "serialized operands")
        require(read(law.goal) == full, law.n)
    require(read(cases[1].weaker) != full, "two distinct choices needed")


def main(um, bridge, dk, folder):
    prove_laws(um, bridge, dk, folder, 4,
               lambda terms: [Step(terms, n) for n in NAMES],
               readback, lambda cases: cases[1].weaker)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
