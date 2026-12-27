"""An open chain needs two contacts to sustain two active anchors."""

from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


NAMES = ("advance", "finish", "retain")


class Frontier(Law):
    def __init__(self, terms, name):
        super().__init__(terms, name)
        require(len(terms.inputs) == 10, "ten inputs")
        a, b, c, d, x, y, z, t, u, v = range(2, 12)

        def all_of(*bits):
            return -self.any([-k for k in bits])

        def invariant(a, b, c, d, x, y):
            # Two threshold bits per count. The last active anchor can
            # owe its right contact exactly when the anchor itself is cold.
            return all_of(self.any([-b, a]), self.any([-d, c]),
                          self.any([-x, a]), self.any([-y, x]),
                          self.any([-a, c]), self.any([-b, d, y]))

        def append(one, two, bit):
            return self.any([one, bit]), self.any([two, self.both(one, bit)])

        if name == "advance":
            # z is a hot flank. t and u say active and hot at the new anchor.
            weak = self.both(invariant(a, b, c, d, x, y), self.any([-t, u, z, x]))
            given = self.both(weak, self.any([-y, z, t]))
            hot = append(*append(c, d, z), u)
            bad = -invariant(*append(a, b, t), *hot, t, self.both(t, -u))
            self.broken = terms.neg(terms.conjoin([self.sym(weak), self.sym(bad)]))
        elif name == "finish":
            given = all_of(invariant(a, b, c, d, x, y), self.any([-y, z]), b)
            bad = -append(c, d, z)[1]
        else:
            # Two anchors and an ordinary neighbour of each. Keep the
            # old colour of the only anchor with any live incidence.
            first, second = (a, b), (c, d)
            left, right = (x, y), (z, t)

            def same(i, j):
                return -self.any([self.xor(k, l) for k, l in zip(i, j)])

            chosen = tuple(self.any([self.both(v, j), self.both(-v, i)])
                           for i, j in zip(first, second))
            given = all_of(-self.both(u, v), self.any([-u, -same(first, left)]),
                           self.any([-v, -same(second, right)]))
            bad = self.any([self.both(u, same(chosen, left)),
                            self.both(v, same(chosen, right))])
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
            a, b, c, d, x, y, z, t, u, v = [(word >> i) & 1 for i in range(10)]
            active, contacts = a + b, c + d
            valid = a >= b and c >= d and active >= x >= y
            ok = valid and contacts >= min(active, 1) and contacts + y >= active
            if case.n == "advance":
                weak = ok and (not t or u or z or x)
                given = weak and (not y or z or t)
                # Decode the output even on malformed input thresholds.
                new = min((2 if b else a) + t, 2)
                hot = min((2 if d else c) + z + u, 2)
                malformed = (b and not (a or t)) or (d and not (c or z or u))
                debt = t * (1 - u)
                bad = malformed or hot < min(new, 1) or hot + debt < new
                if weak and bad:
                    broken |= 1 << word
            elif case.n == "finish":
                given = ok and active == 2 and y <= z
                bad = (2 if d else c) + z < 2
            else:
                first, second = a + 2*b, c + 2*d
                left, right = x + 2*y, z + 2*t
                labels = ([left] if u else []) + ([right] if v else [])
                given = (len(labels) <= 1 and (not u or first != left) and
                         (not v or second != right))
                bad = (second if v else first) in labels
            count += given
            require(tuple((r >> word) & 1 for r in fields) == (given, bad), case.n)
        require(count > 0 and read(case.goal) == full, "nonvacuous implication")
        if case.n == "advance":
            require(read(case.broken) ^ full == broken != 0, "missing right contact")
            print("failures without the right contact", broken.bit_count())


def main(um, bridge, dk, folder):
    prove_laws(um, bridge, dk, folder, 4,
               lambda t: [Frontier(t, name) for name in NAMES],
               readback, lambda cs: cs[0].broken)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
