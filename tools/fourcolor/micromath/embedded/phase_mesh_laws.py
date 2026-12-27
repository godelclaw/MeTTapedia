"""Compose and reverse the parity constraints across several open edges."""

from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


NAMES = ("splice", "port", "propagate", "cut", "cycle")


class Mesh(Law):
    def __init__(self, terms, name):
        super().__init__(terms, name)
        require(len(terms.inputs) == 10, "common interface")
        x, y, u, v, p, q = range(2, 8)
        xor = self.xor
        if name == "splice":
            # Two prescribed changes. The shifts on the common component
            # must be the same in both requests.
            loose = self.both(-xor(xor(x, y), p), -xor(xor(u, v), q))
            given = self.both(loose, -xor(y, u))
            bad = xor(xor(x, v), xor(p, q))
            self.broken = terms.neg(terms.conjoin([self.sym(loose), self.sym(bad)]))
        elif name == "port":
            # Original tip bits x,y. Shift u,v. Common base p.
            given = -xor(q, xor(xor(x, y), xor(u, v)))
            bad = xor(q, xor(xor(p, xor(x, u)), xor(p, xor(y, v))))
        elif name == "propagate":
            # Two conserved rows, comparison on the matching unchanged.
            given = self.both(-xor(xor(x, y), p), -xor(xor(u, v), p))
            bad = xor(xor(x, u), xor(y, v))
        elif name == "cut":
            # Add two cuts. The endpoint differences add too.
            given = self.both(-xor(xor(x, y), p), -xor(xor(u, v), q))
            bad = xor(xor(xor(x, u), xor(y, v)), xor(p, q))
        else:
            require(name == "cycle", "case")
            # Closing the outer endpoints requires zero total parity.
            given = self.both(-xor(xor(x, y), p), -xor(xor(y, u), q))
            bad = xor(xor(p, q), xor(u, x))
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
            if case.n == "splice":
                loose = (x+y+p) % 2 == (u+v+q) % 2 == 0
                given = loose and y == u
                bad = (x+v+p+q) % 2
                if loose and bad:
                    broken |= 1 << word
            elif case.n == "port":
                given = (q+x+y+u+v) % 2 == 0
                left, right = (p+x+u) % 2, (p+y+v) % 2
                bad = (left != right) != bool(q)
            elif case.n == "propagate":
                given = (x+y+p) % 2 == (u+v+p) % 2 == 0
                bad = (x != u) != (y != v)
            elif case.n == "cut":
                given = (x+y+p) % 2 == (u+v+q) % 2 == 0
                bad = ((x != u) + (y != v) + p + q) % 2
            else:
                given = (x+y+p) % 2 == (y+u+q) % 2 == 0
                bad = (p+q+u+x) % 2
            require(tuple((v >> word) & 1 for v in fields) == (given, bad), case.n)
        require(read(case.goal) == full, "valid implication")
        if case.n == "splice":
            require(read(case.broken) ^ full == broken != 0, "shared shift")
            print("failures without a common shift", broken.bit_count())


def main(um, bridge, dk, folder):
    prove_laws(um, bridge, dk, folder, 4,
               lambda t: [Mesh(t, name) for name in NAMES],
               readback, lambda cs: cs[0].broken)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
