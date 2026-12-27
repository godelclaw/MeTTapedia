"""Local parity and carry rules for balancing all prefixes of an ordered boundary."""

from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


NAMES = ("fuse", "discharge", "signed", "thread")


class Balance(Law):
    def __init__(self, terms, name):
        super().__init__(terms, name)
        require(len(terms.inputs) == 10, "ten inputs")
        a, b, p, q, x, y, h, k, i, j = range(2, 12)
        xor = self.xor

        def all_of(*bits):
            return -self.any([-v for v in bits])

        if name == "fuse":
            # a,b are the two original demands. After identifying these tags,
            # the suffix contributes p,q. Its prescribed parity includes a one.
            first = self.both(-xor(x, xor(p, a)), -xor(y, xor(q, b)))
            given = self.both(first, xor(xor(p, q), xor(a, b)))
            bad = -xor(x, y)
            self.broken = terms.neg(terms.conjoin([self.sym(first), self.sym(bad)]))
        elif name == "discharge":
            # On one tag, restore both signs in the same pair. h and k
            # encode the incoming and outgoing totals divided by two.
            given = all_of(-xor(xor(x, y), a), self.any([a, -xor(x, h)]),
                           -xor(k, -xor(h, a)))
            # Require opposite signs for no change and an inward double
            # step for a change.
            bad = -self.any([self.both(-xor(h, k), xor(x, y)),
                             all_of(-h, k, -x, -y), all_of(h, -k, x, y)])
        elif name == "signed":
            # a,b specify the two banks independently. The suffix requests
            # x,y with the original parity of the signed readings. Decode
            # h,k on their own banks before testing the physical changes.
            given = all_of(-xor(xor(x, y), xor(xor(p, a), xor(q, b))),
                           -xor(h, xor(x, a)), -xor(k, xor(y, b)))
            bad = xor(xor(p, h), xor(q, k))
        else:
            # At a vertex, adding the same two-colour difference on two
            # edges exchanges them and preserves the third. Edges are
            # encoded as two bits in the Klein group.
            given = all_of(self.any([a, b]), self.any([p, q]), self.any([x, y]),
                           -xor(xor(a, p), x), -xor(xor(b, q), y),
                           -xor(h, xor(a, x)), -xor(k, xor(b, y)),
                           -xor(i, xor(p, x)), -xor(j, xor(q, y)))
            bad = self.any([xor(h, p), xor(k, q), xor(i, a), xor(j, b)])
        self.fields = list(map(self.sym, (given, bad)))
        self.finish([given, bad])


def readback(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    require(tuple(s.n for s in cases) == NAMES, "law order")
    for case in cases:
        require(parts(neg(case.goal)) == tuple(case.fields), "statement shape")
        fields = list(map(read, case.fields))
        broken = count = 0
        for word in range(1024):
            a, b, p, q, x, y, h, k, i, j = [(word >> d) & 1 for d in range(10)]
            if case.n == "fuse":
                first = (p ^ x, q ^ y) == (a, b)
                given, bad = first and (p ^ q) != (a ^ b), x == y
                if first and bad:
                    broken |= 1 << word
            elif case.n == "discharge":
                given = ((x ^ y) == a and (a or x == h) and (h == k) == bool(a))
                bad = 2*h + (1-2*x) + (1-2*y) != 2*k
            elif case.n == "signed":
                given = ((p ^ a ^ q ^ b) == (x ^ y) and
                         (h ^ a, k ^ b) == (x, y))
                bad = (p != h) != (q != k)
            else:
                u, v, w, new_u, new_v = [(word >> d) & 3 for d in range(0, 10, 2)]
                given = {u, v, w} == {1, 2, 3} and (new_u, new_v) == (u ^ w, v ^ w)
                bad = (new_u, new_v) != (v, u)
            count += given
            require(tuple((r >> word) & 1 for r in fields) == (given, bad), case.n)
        require(count > 0 and read(case.goal) == full, "nonvacuous implication")
        if case.n == "fuse":
            require(read(case.broken) ^ full == broken != 0, "missing offset")
            print("failures without the combined parity condition", broken.bit_count())


def main(um, bridge, dk, folder):
    prove_laws(um, bridge, dk, folder, 4,
               lambda t: [Balance(t, name) for name in NAMES],
               readback, lambda cs: cs[0].broken)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
