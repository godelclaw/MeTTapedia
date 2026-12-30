"""Why four turns cannot replace the five used in the ternary sum.

The five columns are positions of the repeated colour on the rim.
Each position occurs four times. Two Boolean wires select one of
these visits, and the same choice is shared by all triangles.
"""

from argparse import ArgumentParser
from itertools import product
from pathlib import Path
import shutil

from compose import link
from layer_laws import Law
from midpoint import prove_laws
from pentagon_laws import wrong_projection
from phase_splice_law import decode
from port_laws import measure
from readback import require
from reindex import Reindex
from replay import rejected, verify
from spin import fields, read_graph
from triad import spin

CYCLE = range(5)
SLOTS = (1, 3, 4)
TIMES = (13, 10, 7, 4, 1)


def visit(s, phase):
    # 3t = s modulo 5. The four choices use the same local coordinates
    # after rotation of s because adding 12 is a multiple of four.
    return (12*s + 5*phase) % 20


def canonical(row):
    return tuple(v * row[0] for v in row)


def records(n):
    field = fields(n)
    edges = read_graph(n)
    links = [set() for _ in field[0]]
    for i, j in edges:
        links[i].add(j)
        links[j].add(i)
    triangles = [(i, j, k) for i, j in sorted(edges) if i
                 for k in sorted(links[i] & links[j]) if j < k]
    require(len(triangles) == 175 + 60*n, "exterior triangles")
    # Normalize at rim 1 through 5. Output 1 means positive orientation.
    inputs = []
    for t, p in enumerate(field):
        shift = (3*t) % 5
        row = tuple(range(1, 6))
        m = {p[j]: (0, 2, 0, 1, 3)[(i-shift) % 5] for i, j in enumerate(row)}
        require(len(m) == len(set(m.values())) == 4, "renaming")
        q = tuple(m[a] for a in p)
        require(all(q[j] == (0, 2, 0, 1, 3)[(i-shift) % 5] for i, j in enumerate(row)),
                "repeated position")
        require(all(q[i] != q[j] for i, j in edges if i), "proper on the disk")
        inputs.append(q)
    base, seen = {}, set()
    for f in triangles:
        r = canonical(tuple(1 if spin(q, f) == 1 else -1 for q in inputs))
        require(all(spin(q, f) in (1, 2) for q in inputs), "sign")
        seen.add(r)
        if max(f) < 91:
            base.setdefault(r, f)
    require(set(base) == seen and len(base) == 25, "all rows on the fixed cap")
    for r in base:
        require(all(canonical(r[i:] + r[:i]) in base for i in range(0, 20, 4)),
                "cap rows closed under the five rotations")
    return base


def check_upper(table):
    p = tuple(1 if i % 2 == 0 else -1 for i in CYCLE)
    require(all((3*t + 1) % 5 == i for i, t in enumerate(TIMES)), "rotation of origin")
    for r in table:
        signs = [r[t]*d for t, d in zip(TIMES, p)]
        require(sum(signs) % 3 != 0, "upper bound on the exterior")
    require(all(sum(p[(i-j) % 5] for j in (2, 3, 4)) % 3 for i in CYCLE),
            "upper bound at the centre")


def anchors(table):
    # With nonzero positions 0 and 2, at most four turns leave room
    # for a cancelling pair at at most one other position.
    for extra in CYCLE:
        for r in table:
            def at(s):
                return {r[visit(s, i)] for i in range(4)}
            if len(at(extra)) == 1 and len(at(0)) == 1 and at(2) == {-r[visit(0, 0)]}:
                break
        else:
            raise ValueError("missing constant row")


class Window(Law):
    """The five sums are live exactly for one distant pair and its complement."""

    def __init__(self, terms):
        super().__init__(terms, "window")
        p = [(i+2, i+7) for i in CYCLE]
        # A low wire minus a high wire modulo three.
        low = [self.both(a, -b) for a, b in p]
        high = [self.both(-a, b) for a, b in p]

        def same(i, j):
            return -self.any((self.xor(low[i], low[j]), self.xor(high[i], high[j])))

        def zero(i, j, k):
            return self.any((self.both(same(i, j), same(j, k)),
                             -self.any((same(i, j), same(j, k), same(i, k)))))

        def pair(i, j, k, l, m):
            return -self.any((-same(i, k), -same(j, l), -same(l, m), same(i, j)))

        self.sums = [-zero((i-2) % 5, (i-3) % 5, (i-4) % 5) for i in CYCLE]
        self.options = [pair(*((i+j) % 5 for j in CYCLE)) for i in CYCLE]
        self.finish([-self.any(-v for v in self.sums), -self.any(self.options)])


class Vote(Law):
    """A signed sum of five vanishes exactly for a four-to-one split."""

    def __init__(self, terms):
        super().__init__(terms, "vote")
        row = list(range(2, 7))
        counts = [1, -1, -1]
        for x in row:
            counts = [self.any((self.both(x, counts[i-1]), self.both(-x, counts[(i+1) % 3])))
                      for i in range(3)]
        self.zeros = counts[0]
        self.split = self.any(-self.any(-self.xor(x, y) for y in row if y != x) for x in row)
        # Wire 7 chooses a direction of the equivalence.
        self.finish([self.xor(self.zeros, 7), -self.xor(self.split, 7)])


def orders(doubled):
    return (doubled, doubled) + tuple(i for i in SLOTS if i != doubled)


def cover(table, doubled):
    """A small list of actual triangular faces, with no oracle in the proof."""
    tests = []
    for r in sorted(table):
        hits = 0
        for i, p in enumerate(product(range(4), repeat=4)):
            a, b, c, d = (r[visit(s, k)] for s, k in zip(orders(doubled), p))
            if a+b == c+d:
                hits |= 1 << i
        tests.append((hits, r))
    left = (1 << 256)-1
    chosen = []
    while left:
        hits, r = max(tests, key=lambda test: (test[0] & left).bit_count())
        require(hits & left, "uncovered pair of visits")
        chosen.append((hits, r))
        left &= ~hits
    for hit, r in reversed(chosen.copy()):
        outside = hit
        for other, t in chosen:
            if t != r:
                outside &= ~other
        if not outside:
            chosen.remove((hit, r))
    return [r for _, r in chosen]

class Four(Law):
    """Two visits at one site, one at each of the other two."""

    def __init__(self, terms, doubled, turn, rows):
        super().__init__(terms, f"pair{doubled}at{turn}")
        self.turn, self.doubled, self.rows = turn, doubled, rows
        h = [(j+turn) % 5 for j in CYCLE]
        self.wires = [self.sym(i+j) for j in (2, 7) for i in h]

        def sign(r, site, variable):
            lo, hi = 2+h[variable], 7+h[variable]
            return self.any(self.both(lo if k & 1 else -lo, hi if k & 2 else -hi)
                            for k in range(4) if r[visit(site, k)] > 0)

        def equal(r):
            a, b, c, d = (sign(r, site, slot)
                          for site, slot in zip(orders(doubled), (doubled, 0) + orders(doubled)[2:]))
            odd = self.xor(a, b)
            return self.both(-self.xor(odd, self.xor(c, d)), self.any((odd, -self.xor(a, c))))

        self.hits = [equal(r) for r in rows]
        self.finish([-x for x in self.hits])
        if turn == 0:
            self.broken = terms.neg(terms.conjoin([self.sym(-x) for x in self.hits[1:]]))


def readback(raw, cases):
    read, neg, split, full = decode(raw, cases)
    base = records(0)
    require(all(set(records(n)) == set(base) for n in (1, 2)), "repeat panel")
    check_upper(base)
    anchors(base)
    require(len(cases) == 17, "two laws and fifteen placements")

    def check(bit, formula):
        mask = sum(1 << x for x in range(1024) if formula(x))
        require(read(bit) == mask, "independent truth table")

    def bits(x, i):
        return ((x >> i) & 1) + 2*((x >> (5+i)) & 1)

    def trit(x, i):
        return (0, 1, -1, 0)[bits(x, i % 5)]

    def units(t, row):
        if len(row) == 1:
            require(t == row[0], "individual premise")
            return
        i = (len(row)+1)//2
        a, b = split(t)
        units(a, row[:i])
        units(b, row[i:])

    w, v = cases[:2]
    h, k = split(neg(w.goal))
    check(h, lambda x: all(sum(trit(x, i-j) for j in (2, 3, 4)) % 3 for i in CYCLE))
    check(k, lambda x: not any(trit(x, i) == trit(x, i+2) != trit(x, i+1)
                              == trit(x, i+3) == trit(x, i+4) for i in CYCLE))
    a, b = split(neg(v.goal))
    check(a, lambda x: ((2*(x & 31).bit_count()-5) % 3 == 0) != bool(x & 32))
    check(b, lambda x: ((x & 31).bit_count() in (1, 4)) == bool(x & 32))
    for i, t in enumerate(w.sums):
        check(w.sym(t), lambda x: sum(trit(x, i-j) for j in (2, 3, 4)) % 3)
    for i, t in enumerate(w.options):
        check(w.sym(t), lambda x: trit(x, i) == trit(x, i+2) != trit(x, i+1)
              == trit(x, i+3) == trit(x, i+4))
    check(v.sym(v.zeros), lambda x: (2*(x & 31).bit_count()-5) % 3 == 0)
    check(v.sym(v.split), lambda x: (x & 31).bit_count() in (1, 4))

    for case in cases:
        require(read(case.goal) == full and not read(neg(case.goal)), "challenge")
        if not isinstance(case, Four):
            continue
        units(neg(case.goal), [case.sym(-i) for i in case.hits])
        t = case.turn
        a, b, c, d = orders(case.doubled)
        for r, bit in zip(case.rows, case.hits, strict=True):
            # For an actual rotated triangle use the inverse time shift.
            s = canonical(tuple(r[(j-12*t) % 20] for j in range(20)))
            require(s in base, "actual triangle on the fixed cap")

            def hits(x):
                def sign(i, slot):
                    k = bits(x, (slot+t) % 5)
                    return s[visit((i+t) % 5, k)]
                return (sign(a, a) + sign(b, 0) - sign(c, c) - sign(d, d)) % 3 == 0

            check(case.sym(bit), hits)
        if not t:
            units(neg(case.broken), [case.sym(-i) for i in case.hits[1:]])
            require(read(case.broken) != full, "each dropped triangle has a witness")
            print("doubled site", a, "triangles", [base[r] for r in case.rows])


def main(um, bridge, dk, folder):
    direct, shared = folder / "direct", folder / "shared"
    table = records(0)
    tests = {i: cover(table, i) for i in SLOTS}
    cases = []
    transport = None

    def make(terms):
        nonlocal transport
        cases.extend([Window(terms), Vote(terms)])
        cases.extend(Four(terms, i, t, tests[i]) for t in CYCLE for i in SLOTS)
        transport = Reindex(terms, ((cases[2+k % 3].goal, c.goal, c.wires)
                                    for k, c in enumerate(cases[5:])))
        return cases

    prove_laws(um, bridge, dk, direct, 4, make, readback, lambda cs: cs[2].broken)
    shared.mkdir()
    for name in ("join", "challenge.umd", "all.umd"):
        shutil.copy2(direct / name, shared / name)
    for c in cases[:5]:
        (shared / c.n).mkdir()
        shutil.copy2(direct / c.n / "proof.ump", shared / c.n / "proof.ump")
    root = cases[0].terms.conjoin([c.goal for c in cases])
    require(cases[0].terms.dump(root) == (shared / "challenge.umd").read_bytes(), "same target")
    steps = link(bridge, dk, shared, cases[:5], root, derived=transport)
    print(steps, "linking instructions", verify(um, shared, shared / "all.ump"))
    rejected(um, direct / "broken", shared / "all.ump")
    wrong_projection(um, shared, steps)
    for output in (direct, shared):
        measure(um, output)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for argument in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(argument, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
