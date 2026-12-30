"""Two six-site identities of the adjacent-pentagon argument over F2."""

from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from strand_laws import broken_join


class Entry(Law):
    """Select a boundary site and read the central, left and right colours."""

    def __init__(self, terms):
        super().__init__(terms, "entry")
        i, j, k, plus, u, a, b, v, gate = range(2, 11)
        xor = self.xor

        def pick(t):
            return self.both(self.both(i if t & 1 else -i, j if t & 2 else -j),
                             k if t & 4 else -k)

        flags = [pick(t) for t in range(6)]

        def at(row):
            return self.any(self.both(flag, bit)
                            for flag, bit in zip(flags, row, strict=True))

        def hit(x, y, colour):
            return self.any([self.both(sign, self.any(flag for flag, name in
                             zip(flags, row, strict=True) if name == colour))
                             for sign, row in ((plus, x), (-plus, y))])

        def centre(colour):
            return hit("012012", "012021", colour)

        end = xor(a, b)
        base = self.any(self.both(centre(str(t)), val) for t, val in enumerate([end, a, b]))
        left = self.both(xor(u, end), xor(hit("212010", "212021", "2"), centre("2")))
        right = self.both(xor(v, end), xor(hit("012102", "012121", "1"), centre("1")))
        out = at([u, a, b, v, xor(b, self.both(plus, v)), xor(a, self.both(plus, u))])
        self.trace = [self.sym(t) for t in (base, left, right, out)]
        current = xor(xor(base, left), right)
        self.finish([-xor(gate, current), xor(gate, out)])
        self.broken = terms.neg(self.sym(xor(xor(base, left), out)))


class Separate(Law):
    """Decompose an arbitrary six-bit target as a sum of the two kinds of row."""

    def __init__(self, terms):
        super().__init__(terms, "separate")
        u, a, b, v, c, d, tag = range(2, 9)
        x, y = self.xor(a, d), self.xor(b, c)
        first = [x, -1, -1, y, y, x]
        second = [self.xor(u, x), a, b, self.xor(v, y), b, a]
        self.trace = [self.sym(t) for t in first + second]
        target = [u, a, b, v, c, d]
        errors = [self.xor(l, self.xor(r, z)) for l, r, z in
                  zip(first, second, target, strict=True)]
        self.finish([-self.xor(tag, self.any(errors)), tag])


def values(word):
    i, plus = word & 7, bool(word & 8)
    u, a, b, v = [word >> j & 1 for j in range(4, 8)]
    left = (u ^ a ^ b) if i == 0 or (plus and i == 5) else 0
    right = (v ^ a ^ b) if i == 3 or (plus and i == 4) else 0
    val = (u, a, b, v, b ^ (plus and v), a ^ (plus and u), 0, 0)[i]
    u, a, b, v, c, d = [word >> j & 1 for j in range(6)]
    x, y = a ^ d, b ^ c
    return [(val ^ left ^ right, left, right, val),
            (x, 0, 0, y, y, x, u ^ x, a, b, v ^ y, b, a)]


def readback(raw, cases):
    read, neg, _, full = decode(raw, cases)
    for i, case in enumerate(cases):
        for j, t in enumerate(case.trace):
            expect = sum(1 << m for m in range(1024) if values(m)[i][j])
            require(read(t) == expect, "serialized boundary terms")
        inputs = [case.sym(x) for x in case.constraints]
        require(case.terms.conjoin(inputs) == neg(case.goal), "serialized constraints")
        for j, t in enumerate(inputs):
            want = sum(1 << m for m in range(1024)
                       if ((m >> 8 & 1) ^ values(m)[0][3] if i == 0 else m >> 6 & 1) == j)
            require(read(t) == want, "gate polarity")
        require(read(case.goal) == full, "law")
    require(read(cases[0].broken) != full, "right edge correction needed")


def main(um, bridge, dk, folder):
    prove_laws(um, bridge, dk, folder, 4,
               lambda t: [Entry(t), Separate(t)], readback, lambda c: c[0].broken)
    measure(um, folder)
    broken_join(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for argument in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(argument, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
