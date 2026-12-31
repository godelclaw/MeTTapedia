"""Two shore switches, a joint acceptance function and three marked sites on a nonagon."""

from argparse import ArgumentParser
from itertools import combinations, product
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from strand_laws import broken_join


GAPS = ((0, 0, 6), (0, 1, 5), (0, 2, 4), (0, 3, 3),
        (1, 1, 4), (1, 2, 3), (2, 2, 2))


class Band(Law):
    def __init__(self, terms, name):
        super().__init__(terms, name)
        l, r = 2, 3
        diff = self.xor(l, r)

        def at(x, y, z):
            return 4 + x + 2*y + 4*z

        def possible(x, y, z):
            return -self.xor(self.xor(x, z), self.both(diff, y))

        if name == "actions":
            x, y, z = 4, 5, 6

            def outcome(a, b):
                def chosen(s):
                    return self.any([self.both(a, s), self.both(b, -s)])

                return -self.any([self.xor(chosen(l), x), self.xor(self.xor(a, b), y),
                                  self.xor(chosen(r), z)])

            switches = self.any(outcome(a, b) for a, b in product((-1, 1), repeat=2))
            left, right = switches, possible(x, y, z)
            self.wires = [left, right]
        elif name == "selection":
            # The eight bits form an arbitrary predicate on complete effects.
            left = self.any(self.both(at(x, y, z), possible(*(2*t-1 for t in (x, y, z))))
                            for x, y, z in product(range(2), repeat=3))
            equal = self.any([at(0, 1, 0), at(1, 1, 1)])
            distinct = self.any([at(1, 1, 0), at(0, 1, 1)])
            right = self.any([at(0, 0, 0), at(1, 0, 1), self.both(-diff, equal),
                              self.both(diff, distinct)])
            self.wires = [left, right, equal, distinct]
            # Each individual bit can take either value. Forgetting the joint
            # condition would therefore admit every nonempty predicate.
            self.broken = terms.neg(self.sym(self.xor(left, self.any(range(4, 12)))))
        elif name == "sites":
            seen = [1, -1, -1, -1]
            for t in range(2, 11):
                for i in range(3, 0, -1):
                    seen[i] = self.any([seen[i], self.both(t, seen[i-1])])

            def orbit(a, b, c):
                require(a+b+c == 6, "gaps")
                return self.any(self.both(2+i, self.both(2+(i+s*(1+a)) % 9,
                                                         2+(i+s*(2+a+b)) % 9))
                                for i, s in product(range(9), (-1, 1)))

            kinds = [orbit(*gaps) for gaps in GAPS]
            left, right = seen[3], self.any(kinds)
            self.wires = [left, right, *kinds]
        else:
            raise ValueError(name)
        self.finish([self.any([left, right]), -self.both(left, right)])


def direct(w, n):
    l, r, *row = [(w >> i) & 1 for i in range(10)]
    outcomes = {(a if l else b, a ^ b, a if r else b)
                for a, b in product(range(2), repeat=2)}
    if n == 0:
        x, y, z = row[:3]
        left = (x, y, z) in outcomes
        right = (x ^ z) == ((l ^ r) & y)
        fields = [left, right]
    elif n == 1:
        left = any(row[x+2*y+4*z] for x, y, z in outcomes)
        equal, distinct = row[2] or row[7], row[3] or row[6]
        right = row[0] or row[5] or (equal if l == r else distinct)
        fields = [left, right, equal, distinct]
    else:
        marked = [i for i in range(9) if (w >> i) & 1]
        shapes = {tuple(sorted((b-a-1, c-b-1, a+8-c)))
                  for a, b, c in combinations(marked, 3)}
        left, right = len(marked) >= 3, bool(shapes.intersection(GAPS))
        fields = [left, right, *(x in shapes for x in GAPS)]
    return [bool(left or right), not (left and right)], fields


def readback(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    require(len(cases) == 3, "number of assertions")

    def gates(t, row):
        if len(row) == 1:
            require(t == row[0], "guard")
        else:
            x, y = parts(t)
            m = (len(row)+1)//2
            gates(x, row[:m])
            gates(y, row[m:])

    for n, case in enumerate(cases):
        expected = [direct(w, n) for w in range(1024)]
        for k, row in enumerate([case.constraints, case.wires]):
            targets = zip(*(e[k] for e in expected), strict=True)
            for x, column in zip(row, targets, strict=True):
                value = read(case.symbols[abs(x)]) ^ (full if x < 0 else 0)
                require(value == sum(int(b) << t for t, b in enumerate(column)), "wire")
        gates(neg(case.goal), list(map(case.sym, case.constraints)))
        require(read(case.goal) == full, "law")
    expect = sum(1 << w for w in range(1024)
                 if direct(w, 1)[1][0] == bool(w >> 2))
    require(read(cases[1].broken) == expect != full, "independent choices")
    require(not (expect >> (4 << 3)) & 1, "same ends with only the left cut and middle accepted")


def main(um, bridge, dk, folder):
    def laws(t):
        return [Band(t, label) for label in ("actions", "selection", "sites")]

    prove_laws(um, bridge, dk, folder, 4, laws, readback, lambda c: c[1].broken)
    measure(um, folder)
    broken_join(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for argument in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(argument, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
