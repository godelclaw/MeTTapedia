"""Colour-pair rules for persistent spokes, in coordinates with difference 01."""

from argparse import ArgumentParser
from pathlib import Path

from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from rim_floor import Rim


class Loss(Rim):
    """The two other sites had the same old colour."""

    def __init__(self, terms):
        super().__init__(terms, "loss")
        x, y, a, b, c, d, z, t, u = range(2, 11)
        xor = self.xor
        guards = [self.any([xor(x, a), xor(y, b)]), self.any([xor(x, c), xor(y, d)]),
                  -xor(x, a), -xor(z, t), -xor(x, c), xor(z, u)]
        bad = self.any([xor(a, c), xor(b, d), xor(a, x), -xor(y, b)])
        self.control = terms.neg(self.sym(self.both(self.all_of(guards[1:]), bad)))
        self.finish([self.all_of(guards), bad])


class Split(Rim):
    """Apply the chosen half of a round before the other half."""

    def __init__(self, terms):
        super().__init__(terms, "split")
        x, y, a, b, z, t, h, k, f, g = range(2, 12)
        xor = self.xor
        old = self.any([xor(x, a), xor(y, b)])
        new = self.any([xor(z, h), xor(t, k)])
        guards = [old, new, -xor(x, z), -xor(a, h)]
        left = xor(y, self.both(-xor(f, x), xor(y, t)))
        right = xor(b, self.both(-xor(f, a), xor(b, k)))
        same = self.both(-xor(x, a), -xor(left, right))
        stale = self.all_of([-xor(x, f), -xor(left, g), self.any([xor(z, f), xor(t, g)])])
        bad = self.any([same, stale])
        self.control = terms.neg(self.sym(self.both(self.all_of(guards[1:]), bad)))
        self.finish([self.all_of(guards), bad])


def obligations(code):
    x, y, a, b, c, d, z, t, u, v = (code >> i & 1 for i in range(10))
    p = (2*x+y, 2*a+b, 2*c+d)
    q = (2*x+z, 2*a+t, 2*c+u)
    yield p[0] not in p[1:] and q[0] == q[1] == (q[2] ^ 1), p[1:] != (p[0] ^ 1,)*2
    old, new, mark = p[:2], (p[2], 2*z+t), 2*u+v
    mid = [(i & 2) + (j & 1) if (i ^ mark) < 2 else i
           for i, j in zip(old, new, strict=True)]
    legal = old[0] != old[1] and new[0] != new[1] and all(
        (i ^ j) < 2 for i, j in zip(old, new, strict=True))
    yield legal, mid[0] == mid[1] or (mid[0] == mark != new[0])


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
        return [Loss(terms), Split(terms)]

    prove_laws(um, bridge, dk, folder, 4, cases, inspect, lambda laws: laws[1].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
