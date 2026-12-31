"""Four local laws for composition and overlap on alternating circuits."""

from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from strand_laws import broken_join


class Support(Law):
    """Two wires per Klein value. Input bits 0..3 and 4..7 can instead
    describe sets of values, indexed in the order 00, 01, 10, 11.
    """

    def add(self, a, b):
        return tuple(self.xor(x, y) for x, y in zip(a, b, strict=True))

    def equal(self, a, b):
        return -self.any(self.add(a, b))

    def value(self, k):
        return tuple(1 if (k >> t) & 1 else -1 for t in (0, 1))

    def read(self, row, x):
        return self.any(self.both(a, self.equal(x, self.value(k))) for k, a in enumerate(row))

    def full(self, row):
        return -self.any(-k for k in row)

    def __init__(self, terms, name):
        super().__init__(terms, name)
        x, y, z, t, u = ((2+2*k, 3+2*k) for k in range(5))
        a, b = [list(range(i, i+4)) for i in (2, 6)]
        if name == "pair":
            # Two fillings have the same shift on adjacent free edges.
            two = self.add(x, y)
            other = self.add(z, t)
            l, r = self.add(x, z), self.add(y, t)
            self.wires = [*two, *other, *l, *r]
            self.finish([self.equal(two, u), self.equal(other, u), -self.equal(l, r)])
        elif name == "glue":
            # Shift the right-hand mask by the relative frame before joining.
            right = [self.read(b, self.add(self.value(k), u)) for k in range(4)]
            combined = [self.any(v) for v in zip(a, right, strict=True)]
            left = [self.read(a, self.add(self.value(k), u)) for k in range(4)]
            reverse = [self.any(v) for v in zip(left, b, strict=True)]
            self.wires = [*right, *combined, *left, *reverse]
            self.finish([self.full(combined), -self.full(reverse)])
        elif name == "price":
            # A change of frame permutes overlap costs by XOR.
            d = self.add(x, z)
            moved = self.add(d, u)
            target = self.add(u, self.value(3))
            self.wires = [*d, *moved, *target]
            self.finish([self.equal(y, target), self.xor(self.both(*moved), self.equal(d, y))])
        elif name == "independent":
            # a records colours in a trial. b records differences. The
            # reconstruction and the cost-minimizing shift may differ.
            separate = self.both(-self.full(a), -self.full(b))
            together = self.any(self.both(-p, -b[i ^ 3]) for i, p in enumerate(a))
            self.wires = [separate, together]
            self.finish([together, -separate])
            self.broken = terms.neg(terms.conjoin([self.sym(v) for v in (separate, -together)]))
        else:
            raise ValueError(name)


def direct(w, n):
    def bits(i):
        return [i & 1, (i >> 1) & 1]

    x, y, z, t, u = [(w >> (2*i)) & 3 for i in range(5)]
    a, b = [set(j for j in range(4) if (w >> (i+j)) & 1) for i in (0, 4)]
    if n == 0:
        l, r, p, q = x ^ y, z ^ t, x ^ z, y ^ t
        return [l == u, r == u, p != q], [*bits(l), *bits(r), *bits(p), *bits(q)]
    if n == 1:
        right = {v ^ u for v in b}
        joined = a | right
        left = {v ^ u for v in a}
        return [len(joined) == 4, len(left | b) < 4], [
            j in s for s in (right, joined, left, left | b) for j in range(4)]
    if n == 2:
        d = x ^ z
        return [y == (3 ^ u), ((d ^ u) == 3) != (d == y)], [*bits(d), *bits(d ^ u), *bits(3 ^ u)]
    separate = max(len(a), len(b)) < 4
    together = any(c not in a and c ^ 3 not in b for c in range(4))
    return [together, not separate], [separate, together]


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
        _, (separate, together) = direct(w, 3)
        if not separate or together:
            expect |= 1 << w
    require(read(cases[3].broken) == expect != full, "independent shifts need not coincide")


def main(um, bridge, dk, folder):
    def laws(t):
        return [Support(t, label) for label in ("pair", "glue", "price", "independent")]

    prove_laws(um, bridge, dk, folder, 4, laws, readback, lambda c: c[3].broken)
    measure(um, folder)
    broken_join(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for argument in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(argument, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
