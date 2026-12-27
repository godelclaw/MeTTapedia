"""Translate one uncovered corner to a parity step and compose two arcs."""



from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


NAMES = ("corner", "jump", "splice", "close", "restore")


class Arc(Law):
    def __init__(self, terms, name):
        super().__init__(terms, name)
        require(len(terms.inputs) == 10, "common interface")
        x, y, u, v, p, q, z = range(2, 9)
        xor = self.xor

        def one(a, b, c):
            return self.any([self.both(xor(a, b), -c), self.both(-self.any([a, b]), c)])

        if name == "corner":
            counted = -xor(u, -self.any([x, y]))
            given = self.both(counted, -self.both(x, y))
            bad = -xor(xor(x, y), u)
            self.broken = terms.neg(terms.conjoin([self.sym(counted), self.sym(bad)]))
        elif name == "jump":
            given = self.both(one(x, y, u), one(x, y, v))
            bad = xor(u, v)
        elif name == "splice":
            # Length parity and blank parity for the two arcs.
            given = self.both(-xor(xor(x, y), xor(u, v)), -xor(xor(y, p), xor(q, z)))
            bad = xor(xor(x, p), xor(xor(u, q), xor(v, z)))
        elif name == "close":
            given = self.both(-xor(xor(x, y), xor(u, v)), -xor(x, y))
            bad = xor(u, v)
        else:
            require(name == "restore", "case")
            # x,y are pin flags. u,v and p,q are original and
            # extended inequalities on the two bits of a name.
            shared = self.both(x, y)
            agrees = self.both(-xor(u, p), -xor(v, q))
            given = self.both(self.any([-shared, self.both(agrees, self.any([u, v]))]),
                              self.any([shared, p, q]))
            bad = -self.any([p, q])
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
            x, y, u, v, p, q, z = [(word >> i) & 1 for i in range(7)]
            if case.n == "corner":
                counted = (x+y == 0) == u
                given = counted and x+y < 2
                bad = (x+y+u) % 2 == 0
                if counted and bad:
                    broken |= 1 << word
            elif case.n == "jump":
                given = x+y+u == x+y+v == 1
                bad = u != v
            elif case.n == "splice":
                given = (x+y+u+v) % 2 == (y+p+q+z) % 2 == 0
                bad = (x+p+u+q+v+z) % 2
            elif case.n == "close":
                given = (x+y+u+v) % 2 == 0 and x == y
                bad = u != v
            else:
                given = (u+v > 0 and (u, v) == (p, q)) if x+y == 2 else p+q > 0
                bad = p+q == 0
            require(tuple((v >> word) & 1 for v in fields) == (given, bad), case.n)
        require(read(case.goal) == full, "valid implication")
        if case.n == "corner":
            require(read(case.broken) ^ full == broken != 0, "adjacent marks")
            print("failures without independence", broken.bit_count())


def main(um, bridge, dk, folder):
    prove_laws(um, bridge, dk, folder, 4,
               lambda t: [Arc(t, name) for name in NAMES],
               readback, lambda cs: cs[0].broken)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
