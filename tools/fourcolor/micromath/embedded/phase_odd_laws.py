"""Two independent openings, parity at a cut and the final colour class."""

from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


NAMES = ("union", "sum", "shift", "finish", "route")


class Chords(Law):
    def __init__(self, terms, name):
        super().__init__(terms, name)
        require(len(terms.inputs) == 10, "common interface")
        x, y, u, v, p, q = range(2, 8)
        xor = self.xor
        if name == "union":
            # Direction (1,0). Requests u,v are confined to original (1,0)
            # edges. On y=0 each change must be precisely its request.
            request = self.any([u, v])
            allowed = self.any([-request, self.both(x, -y)])
            exact = self.any([y, self.both(-xor(u, p), -xor(v, q))])
            loose = self.both(allowed, exact)
            given = self.both(loose, -self.both(u, v))
            outside = self.any([y, xor(x, xor(p, q))])
            target = self.any([request, self.both(-x, -y)])
            bad = xor(-outside, target)
            self.broken = terms.neg(terms.conjoin([self.sym(loose), self.sym(bad)]))
        elif name == "sum":
            # Two closed changes still have even incidence after cancellation.
            given = self.both(-xor(x, xor(y, u)), -xor(v, xor(p, q)))
            bad = xor(xor(x, v), xor(xor(y, p), xor(u, q)))
        elif name == "shift":
            # Two pairs of endpoints separated by the same component cut.
            given = self.both(xor(x, y), -xor(xor(x, y), xor(u, v)))
            bad = -xor(u, v)
        elif name == "finish":
            # After a (1,0) change and then a (0,1) change, the final
            # nonzero colour is (0,1) exactly when its first bit is zero.
            first, last = xor(x, p), xor(y, q)
            given = self.any([first, last])
            gap = self.both(-first, -y)
            bad = xor(gap, self.both(-y, self.both(-first, last)))
        else:
            require(name == "route", "case")
            # Move one zero. At an unrestricted edge all flips are safe.
            given = self.any([y, -xor(p, xor(-x, u))])
            bad = xor(self.both(-y, -xor(x, p)), self.both(-y, u))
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
            if case.n == "union":
                request = u or v
                loose = (not request or (x, y) == (1, 0)) and (y or (p, q) == (u, v))
                given = loose and u + v <= 1
                bad = ((x ^ p ^ q, y) == (0, 0)) != ((x, y) == (0, 0) or request)
                if loose and bad:
                    broken |= 1 << word
            elif case.n == "sum":
                given = (x+y+u) % 2 == (v+p+q) % 2 == 0
                bad = ((x != v) + (y != p) + (u != q)) % 2
            elif case.n == "shift":
                given = x != y and (x+y+u+v) % 2 == 0
                bad = u == v
            elif case.n == "finish":
                after = (x ^ p, y ^ q)
                given = after != (0, 0)
                bad = ((x ^ p, y) == (0, 0)) != (not y and after == (0, 1))
            else:
                given = y or (p == ((1-x) ^ u))
                bad = ((x ^ p, y) == (0, 0)) != (not y and u)
            require(tuple((v >> word) & 1 for v in fields) == (given, bad), case.n)
        require(read(case.goal) == full, "valid implication")
        if case.n == "union":
            require(read(case.broken) ^ full == broken != 0, "common request")
            print("failures without disjoint requests", broken.bit_count())


def main(um, bridge, dk, folder):
    prove_laws(um, bridge, dk, folder, 4,
               lambda t: [Chords(t, name) for name in NAMES],
               readback, lambda cs: cs[0].broken)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
