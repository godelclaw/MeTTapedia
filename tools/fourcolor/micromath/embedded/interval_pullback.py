"""Pull a set of accepted words back across one site of a Kempe cut.

For each choice of difference, compare the two descriptions at a site.
The four bits of the set have all remaining word positions fixed and
arbitrary.  They are independent inputs, as are the two switches.
"""

from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


class Pull(Law):
    def __init__(self, terms, difference):
        super().__init__(terms, "pull" + str(difference))
        self.difference = difference
        x, y, side, first, second, claimed = range(2, 8)
        row = list(range(8, 12))

        def choose(s, u, v):
            return self.any([self.both(s, u), self.both(-s, v)])

        def read(a, b, values):
            lo = choose(a, values[1], values[0])
            hi = choose(a, values[3], values[2])
            return choose(b, hi, lo)

        changed = row[:]
        other = [j for j in range(1, 4) if j != difference]
        for (u, v), switch in [((0, difference), first), (other, second)]:
            active = self.both(side, switch)
            changed[u] = choose(active, row[v], row[u])
            changed[v] = choose(active, row[u], row[v])
        table = read(x, y, changed)
        pair = {1: y, 2: x, 3: self.xor(x, y)}[difference]
        swap = self.both(side, choose(pair, second, first))
        a = self.xor(x, swap) if difference & 1 else x
        b = self.xor(y, swap) if difference & 2 else y
        word = read(a, b, row)
        self.finish([-self.xor(table, claimed), self.xor(word, claimed)])
        wrong = self.xor(read(x, y, row), claimed)
        self.control = terms.neg(terms.conjoin([self.sym(self.constraints[0]), self.sym(wrong)]))


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    for law in cases:
        agree, disagree = map(read, parts(neg(law.goal)))
        for bits in range(1024):
            x = bits & 3
            switch = 3 if x in (0, law.difference) else 4
            if (bits & 4) and (bits >> switch) & 1:
                x ^= law.difference
            expected = (bits >> (6+x)) & 1
            proposed = (bits >> 5) & 1
            require((agree >> bits) & 1 == (expected == proposed), "permuted set")
            require((disagree >> bits) & 1 == (expected != proposed), "exchanged word")
        require(read(law.goal) == full, law.n)
        require(read(law.control) != full, "ignored the switches")


def main(um, bridge, dk, folder):
    def cases(terms):
        return [Pull(terms, d) for d in (1, 2, 3)]

    prove_laws(um, bridge, dk, folder, 4, cases, inspect, lambda laws: laws[-1].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
