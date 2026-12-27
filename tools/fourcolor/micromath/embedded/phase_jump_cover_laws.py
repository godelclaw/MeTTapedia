"""Local rules for recognizing and changing a matching on a sphere."""


from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


NAMES = ("jump", "alternate", "matching", "restore", "combine")


class Opposite(Law):
    def __init__(self, terms, name):
        super().__init__(terms, name)
        require(len(terms.inputs) == 10, "common interface")
        x, y, u, v, p, q = range(2, 8)
        xor = self.xor

        def one(a, b, c):
            return self.any([self.both(xor(a, b), -c),
                             self.both(-self.any([a, b]), c)])

        if name == "jump":
            loose = one(x, y, u)
            given = self.both(loose, -xor(u, v))
            bad = -one(x, y, v)
            self.broken = terms.neg(terms.conjoin([self.sym(loose), self.sym(bad)]))
        elif name == "alternate":
            given = self.both(one(x, y, u), -x)
            bad = -xor(y, u)
        elif name == "matching":
            given = one(x, y, u)
            bad = -one(-self.any([x, y]), -self.any([y, u]), -self.any([u, x]))
        elif name == "restore":
            # Flags x,y and palette entries (u,v),(p,q).
            reserved = self.both(-xor(x, -self.any([u, v])), -xor(y, -self.any([p, q])))
            neq = self.any([xor(u, p), xor(v, q)])
            given = self.both(reserved, self.both(-self.both(x, y), self.any([x, y, neq])))
            bad = -neq
        else:
            require(name == "combine", "case")
            # Triangle differences of one coordinate from each potential.
            def total(a, b, c):
                return xor(xor(xor(a, b), xor(b, c)), xor(c, a))
            given = self.any([x, -x])
            bad = self.any([total(x, y, u), total(v, p, q)])
        self.fields = list(map(self.sym, (given, bad)))
        self.finish([given, bad])


def readback(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    require(tuple(s.n for s in cases) == NAMES, "case order")
    for case in cases:
        require(parts(neg(case.goal)) == tuple(case.fields), "claim")
        fields = list(map(read, case.fields))
        broken = 0
        for word in range(1024):
            x, y, u, v, p, q = [(word >> i) & 1 for i in range(6)]
            if case.n == "jump":
                loose = x+y+u == 1
                given = loose and u == v
                bad = x+y+v != 1
                if loose and bad:
                    broken |= 1 << word
            elif case.n == "alternate":
                given = x+y+u == 1 and x == 0
                bad = y == u
            elif case.n == "matching":
                given = x+y+u == 1
                bad = (x+y == 0) + (y+u == 0) + (u+x == 0) != 1
            elif case.n == "restore":
                left, right = 2*u+v, 2*p+q
                given = (x == (left == 0) and y == (right == 0) and x+y < 2
                         and bool(x+y or left != right))
                bad = left == right
            else:
                given = True
                a, b, c = 2*x+v, 2*y+p, 2*u+q
                bad = (a ^ b) ^ (b ^ c) ^ (c ^ a)
            require(tuple((v >> word) & 1 for v in fields) == (given, bad), case.n)
        require(read(case.goal) == full, "valid implication")
        if case.n == "jump":
            require(read(case.broken) ^ full == broken != 0, "tip equality")
            print("failures without tip equality", broken.bit_count())


def main(um, bridge, dk, folder):
    prove_laws(um, bridge, dk, folder, 4,
               lambda t: [Opposite(t, name) for name in NAMES],
               readback, lambda cs: cs[0].broken)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
