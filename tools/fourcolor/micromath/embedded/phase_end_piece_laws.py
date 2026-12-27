"""Join two list colourings at their shared vertex and read a forced ban."""



from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


NAMES = ("align", "anchor", "inside", "read", "erase")


class Join(Law):
    def __init__(self, terms, name):
        super().__init__(terms, name)
        require(len(terms.inputs) == 10, "common interface")
        a, b, x, y = [(2+i, 3+i) for i in range(0, 8, 2)]

        def same(u, v):
            return self.both(-self.xor(u[0], v[0]), -self.xor(u[1], v[1]))

        def choose(t, u, v):
            return self.any([self.both(t, u), self.both(-t, v)])

        def swap(v):
            return tuple(choose(same(v, a), j, choose(same(v, b), i, k))
                         for i, j, k in zip(a, b, v))

        if name == "align":
            given = -same(x, a)
            bad = same(swap(x), b)
            # Omit the translation of the interior endpoint.
            self.broken = terms.neg(terms.conjoin([self.sym(given), self.sym(same(x, b))]))
        elif name == "anchor":
            given = self.any([a[0], -a[0]])
            bad = -same(swap(a), b)
        elif name == "inside":
            given = -same(x, y)
            bad = same(swap(x), swap(y))
        elif name == "read":
            given = self.both(same(x, a), same(y, b))
            bad = self.xor(same(x, y), same(a, b))
        else:
            require(name == "erase", "case")
            # In {0,1,2} a colour not banned by a but banned by b
            # can be used without shrinking the second list.
            legal = self.both(-self.both(*x), -self.both(*y))
            given = self.both(legal, self.both(-same(x, a), same(x, b)))
            bad = self.both(-same(y, b), same(x, y))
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
            a, b, x, y = [(word >> i) & 3 for i in range(0, 8, 2)]
            p = list(range(4))
            p[a], p[b] = p[b], p[a]
            if case.n == "align":
                given, bad = x != a, p[x] == b
                if given and x == b:
                    broken |= 1 << word
            elif case.n == "anchor":
                given, bad = True, p[a] != b
            elif case.n == "inside":
                given, bad = x != y, p[x] == p[y]
            elif case.n == "read":
                given, bad = x == a and y == b, (x == y) != (a == b)
            else:
                given, bad = x < 3 and y < 3 and x != a and x == b, y != b and x == y
            require(tuple((v >> word) & 1 for v in fields) == (given, bad), case.n)
        require(read(case.goal) == full, "valid implication")
        if case.n == "align":
            require(read(case.broken) ^ full == broken != 0, "missing swap")
            print("failures without translating the interior", broken.bit_count())


def main(um, bridge, dk, folder):
    prove_laws(um, bridge, dk, folder, 4,
               lambda t: [Join(t, name) for name in NAMES],
               readback, lambda cs: cs[0].broken)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
