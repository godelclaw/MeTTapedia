"""Opposite comparisons in a spherical tiling by hexagons."""

from argparse import ArgumentParser
from functools import reduce
from itertools import combinations
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from strand_laws import broken_join


class Wings(Law):
    """Two active central ports give a varying triple with the prescribed differences."""

    def __init__(self, terms):
        super().__init__(terms, "wings")
        spokes = [self.xor(i, i+1) for i in (2, 4, 6)]
        rows = [self.both(spokes[j-1], spokes[j-2]) for j in range(3)]
        centre = self.both(self.any(rows), -self.both(rows[0], spokes[0]))
        x = [-1, spokes[2], spokes[1]]
        gaps = [self.xor(x[j-1], x[j-2]) for j in range(3)]
        mismatch = self.any(self.xor(a, b) for a, b in zip(spokes, gaps))
        choose = self.any(-self.xor(t, 8) for t in gaps)
        self.wires = [*spokes, centre, *x, *gaps, mismatch, choose]
        self.finish([centre, self.any([mismatch, -choose])])


class Pairing(Law):
    """Row and column tests reduce to six products, one per rim edge."""

    def __init__(self, terms):
        super().__init__(terms, "pairing")
        x, y, w = [2, 3, 4], [5, 6, 7], 8
        rim = [self.both(x[i], y[j]) for i in range(3) for j in range(3) if i != j]
        faces = [self.both(self.xor(x[j-1], x[j-2]), self.xor(w, y[j])) for j in range(3)]
        left, right = [reduce(self.xor, row) for row in (rim, faces)]
        self.wires = [*rim, *faces, left, right]
        self.finish([self.xor(left, 9), -self.xor(right, 9)])


class Incidence(Law):
    """A relation selects the two endpoints. The opposite edit preserves that pair."""

    def __init__(self, terms):
        super().__init__(terms, "incidence")
        x, z, r = [2, 3, 4], 5, 6
        bits = [r, r, -1]
        left = reduce(self.xor, (self.both(t, self.xor(z, s)) for t, s in zip(bits, x)))
        right = self.both(r, self.xor(x[0], x[1]))
        mask = [7, 8, 9]
        y = [self.xor(i, j) for i, j in zip((10, 11, -1), mask)]
        test = self.any(self.xor(self.xor(mask[j-1], mask[j-2]), bits[j]) for j in range(3))
        d = [self.xor(self.xor(y[j], y[j-2]), q)
             for j, q in enumerate((self.xor(10, 11), 11, 10))]
        bad = self.any([self.xor(left, right), d[0], self.xor(d[1], r), self.xor(d[2], r)])
        self.wires = [left, right, *y, test, *d, bad]
        self.finish([-test, bad])


class Restore(Law):
    """Private sites want 02 and shared sites start with 01. Align and fill."""

    def __init__(self, terms):
        super().__init__(terms, "restore")
        a, b, m = [2, 3, 4], [5, 6, 7], [8, 9, 10]
        start = self.both(self.xor(a[0], a[2]), -self.xor(b[0], b[1]))
        other = self.xor(m[0], m[2])
        preserve = -self.xor(m[0], m[1])
        turn = self.xor(b[0], b[2])
        c = [self.xor(v, self.both(turn, t)) for v, t in zip(b, m)]
        inside = [(-1, -a[0]), (1, -c[0]), (-1, -a[2])]

        def same(p, q):
            return self.both(-self.xor(p[0], q[0]), -self.xor(p[1], q[1]))

        bad = [self.xor(c[0], c[1])] + [same(x, y) for x, y in combinations(inside, 2)]
        for j, x in enumerate(inside):
            bad.append(same(x, (-1, a[j])))
            bad.extend(same(x, (1, c[k])) for k in range(3) if j != k)
        fail = self.any(bad)
        self.wires = [turn, *c, *(t for x in inside for t in x), *bad]
        self.finish([start, preserve, other, fail])
        self.broken = terms.neg(terms.conjoin([self.sym(t) for t in (start, preserve, fail)]))


def direct(w, n):
    b = [(w >> i) & 1 for i in range(10)]
    if n == 0:
        s = [sum(b[2*i:2*i+2]) % 2 for i in range(3)]
        x = [0, s[2], s[1]]
        g = [x[1] ^ x[2], x[2] ^ x[0], x[0] ^ x[1]]
        centre, differs, available = sum(s) == 2, s != g, b[6] in g
        return [centre, differs or not available], [*s, centre, *x, *g, differs, available]
    if n == 1:
        u, v, w0 = b[:3], b[3:6], b[6]
        side = [u[j]*v[k] for j in range(3) for k in range(3) if j != k]
        row = [(u[j-2] != u[j-1])*(v[j] != w0) for j in range(3)]
        t, r = sum(side) % 2, sum(row) % 2
        return [t != b[7], r == b[7]], [*side, *row, t, r]
    if n == 2:
        u, v, _, z, r, i, j, k, p, q = b
        left = r*((z != u)+(z != v)) % 2
        right = r*(u != v)
        y = [i ^ p, j ^ q, k]
        test = [j ^ k, k ^ i, i ^ j] != [r, r, 0]
        d = [(y[0] ^ y[1]) ^ (p ^ q), y[1] ^ y[2] ^ q, y[0] ^ y[2] ^ p]
        bad = left != right or d != [0, r, r]
        return [not test, bad], [left, right, *y, test, *d, bad]
    a, e, m = b[:3], b[3:6], b[6:9]
    turn = e[0] != e[2]
    c = [x ^ y if turn else x for x, y in zip(e, m)]
    inside = [1-a[0], 3-c[0], 1-a[2]]
    rim = [a[0], 2+c[2], a[1], 2+c[0], a[2], 2+c[1]]
    bad = [c[0] != c[1], *(x == y for x, y in combinations(inside, 2))]
    for j, x in enumerate(inside):
        bad.append(x == rim[2*j])
        bad.extend(x == rim[(2*k+3) % 6] for k in range(3) if j != k)
    guards = [a[0] != a[2] and e[0] == e[1], m[0] == m[1], m[0] != m[2], any(bad)]
    return guards, [turn, *c, *(t for x in inside for t in divmod(x, 2)), *bad]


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
        (start, keep, _, bad), _ = direct(w, 3)
        if not (start and keep and bad):
            expect |= 1 << w
    require(read(cases[3].broken) == expect != full, "the zero edit can fail")


def main(um, bridge, dk, folder):
    def laws(t):
        return [Wings(t), Pairing(t), Incidence(t), Restore(t)]

    prove_laws(um, bridge, dk, folder, 4, laws, readback, lambda c: c[3].broken)
    measure(um, folder)
    broken_join(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for argument in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(argument, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
