"""Two pentagons and the cut which reconciles opposite choices."""

from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from strand_laws import broken_join


class Twins(Law):
    """The centres see a,k,b,i and i,c,j,a respectively."""

    def __init__(self, terms, construct):
        super().__init__(terms, "build" if construct else "read")
        a, b, c, i, j, k = range(2, 8)
        self.rim = [(-1, a), (1, k), (-1, b), (1, i), (-1, c), (1, j)]
        first = self.both(-self.xor(a, b), -self.xor(i, j))
        second = self.both(-self.xor(a, c), -self.xor(i, k))
        fills = self.any([first, second])
        if construct:
            x = (-first, self.any([self.both(first, -a), self.both(-first, -i)]))
            y = (first, self.any([self.both(first, -i), self.both(-first, -a)]))
        else:
            x, y = (8, 9), (10, 11)

        def clash(u, v):
            return self.both(-self.xor(u[0], v[0]), -self.xor(u[1], v[1]))

        bad = [clash(x, y)] + [clash(x, v) for v in self.rim[:4]]
        bad.extend(clash(y, v) for v in [*self.rim[3:], self.rim[0]])
        good = -self.any(bad)
        self.wires = [first, second, fills, *x, *y, *bad, good]
        self.finish([fills, -good] if construct else [good, -fills])


class Return(Law):
    """Enter between sites 0 and 1. There is only one further jump."""

    def __init__(self, terms):
        super().__init__(terms, "return")
        a, k, b, i, c, j = sites = list(range(2, 8))
        jumps = [self.xor(x, sites[(t+1) % 6]) for t, x in enumerate(sites)]
        repeat = self.any(self.both(u, v) for u, v in combinations(jumps[1:], 2))
        left = self.xor(a, b)
        right = self.both(self.xor(k, i), self.xor(k, j))
        miss = -self.any([left, right])
        self.wires = [*jumps, repeat, left, right]
        self.finish([jumps[0], -repeat, miss])
        self.broken = terms.neg(terms.conjoin([self.sym(jumps[0]), self.sym(miss)]))


class Transfer(Law):
    """Correct a missed difference while keeping another prescribed pair."""

    def __init__(self, terms):
        super().__init__(terms, "transfer")
        a, b, c, d, x, y, z, t, u, v = range(2, 12)
        left = self.xor(self.xor(a, x), self.xor(b, y))
        right = self.xor(self.xor(c, z), self.xor(d, t))
        self.wires = [left, right]
        self.finish([self.xor(self.xor(a, b), u), -self.xor(self.xor(c, d), v),
                     self.xor(x, y), -self.xor(z, t),
                     self.any([self.xor(left, u), self.xor(right, v)])])


def direct(w, n):
    bits = [(w >> i) & 1 for i in range(10)]
    if n == 3:
        a, b, c, d, x, y, z, t, u, v = bits
        r = (x ^ a) ^ (y ^ b)
        s = (z ^ c) ^ (t ^ d)
        return [(a ^ b) != u, (c ^ d) == v, x != y, z == t, (r, s) != (u, v)], [r, s]
    if n == 2:
        jump = [bits[i] != bits[(i+1) % 6] for i in range(6)]
        extra = sum(jump[1:]) > 1
        left = bits[0] != bits[2]
        right = bits[3] == bits[5] != bits[1]
        return [jump[0], not extra, not left and not right], [*jump, extra, left, right]
    a, b, c, i, j, k = bits[:6]
    rim = [a, k+2, b, i+2, c, j+2]
    first = (a, i) == (b, j)
    second = (a, i) == (c, k)
    apply = first or second
    if n:
        x, y = 1-a, 3-i
        if not first:
            x, y = y, x
    else:
        x, y = 2*bits[6]+bits[7], 2*bits[8]+bits[9]
    bad = [x == y] + [x == t for t in rim[:4]] + [y == t for t in rim[3:]+rim[:1]]
    legal = not any(bad)
    return ([apply, not legal] if n else [legal, not apply],
            [first, second, apply, x//2, x%2, y//2, y%2, *bad, legal])


def readback(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    require(len(cases) == 4, "number of assertions")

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
    expect = 0
    for w in range(1024):
        (enter, _, miss), _ = direct(w, 2)
        if not (enter and miss):
            expect |= 1 << w
    require(read(cases[2].broken) == expect != full, "an arbitrary mask is insufficient")


def main(um, bridge, dk, folder):
    def laws(t):
        return [Twins(t, False), Twins(t, True), Return(t), Transfer(t)]

    prove_laws(um, bridge, dk, folder, 4, laws, readback, lambda c: c[2].broken)
    measure(um, folder)
    broken_join(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for argument in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(argument, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
