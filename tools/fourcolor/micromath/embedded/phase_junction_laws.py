"""Side-bit transport, junction constraints and parity completion."""

from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


NAMES = ("carry", "request", "reverse", "concatenate", "flow")


class Junction(Law):
    def __init__(self, terms, name):
        super().__init__(terms, name)
        require(len(terms.inputs) == 10, "common interface")
        x, y, u, v, p, q = range(2, 8)
        xor = self.xor
        if name == "carry":
            given = self.both(xor(x, y), xor(p, q))
            bad = xor(xor(x, p), xor(y, q))
            self.broken = terms.neg(terms.conjoin([self.sym(xor(x, y)), self.sym(bad)]))
        elif name == "request":
            given = xor(xor(u, p), xor(v, q))
            accepts = xor(xor(x, p), xor(y, q))
            same = -xor(xor(x, u), xor(y, v))
            bad = xor(accepts, same)
        elif name == "reverse":
            flip = -xor(x, u)
            given = -xor(xor(x, u), xor(y, v))
            bad = self.any([-xor(x, xor(u, flip)), -xor(y, xor(v, flip))])
        elif name == "concatenate":
            given = self.both(-xor(xor(x, u), p), -xor(xor(u, y), q))
            bad = xor(xor(x, y), xor(p, q))
        else:
            require(name == "flow", "case")
            given = xor(xor(x, u), y)
            bad = xor(xor(-x, -u), -y)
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
            if case.n == "carry":
                given = x != y and p != q
                bad = (x == p) != (y == q)
                if x != y and bad:
                    broken |= 1 << word
            elif case.n == "request":
                given = (u+p+v+q) % 2
                bad = ((x+p+y+q) % 2 == 1) != ((x == u) == (y == v))
            elif case.n == "reverse":
                given = (x == u) == (y == v)
                left, right = (1-u, 1-v) if x == u else (u, v)
                bad = x == left or y == right
            elif case.n == "concatenate":
                given = (x+u) % 2 == p and (u+y) % 2 == q
                bad = (x+y+p+q) % 2
            else:
                given = (x+u+y) % 2
                bad = (3-x-u-y) % 2
            require(tuple((v >> word) & 1 for v in fields) == (given, bad), case.n)
        require(read(case.goal) == full, "valid implication")
        if case.n == "carry":
            require(read(case.broken) ^ full == broken != 0, "missing tag constraint")
            print("failures without alternating edge labels", broken.bit_count())


def main(um, bridge, dk, folder):
    prove_laws(um, bridge, dk, folder, 4,
               lambda t: [Junction(t, name) for name in NAMES],
               readback, lambda cs: cs[0].broken)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
