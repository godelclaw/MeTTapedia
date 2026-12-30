"""A square identity detects the shared triangles of two punctures.

Ten bits record the squares of the orientations in their five openings each.
Compare one stock proof per placement with a single stock proof transported
to each choice of distinguished positions on the two rims.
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

CYCLE = range(5)


class Joint(Law):
    def __init__(self, terms, i, j):
        super().__init__(terms, f"pair{i}{j}")
        self.positions = i, j
        x, y = [[offset+(n+k) % 5 for k in CYCLE] for offset, n in ((2, i), (7, j))]
        self.wires = [self.sym(u) for u in x+y]

        def zero(row):
            return self.any(-u for u in row)

        def admissible(row):
            # A triangle is exterior or lost at two cyclically consecutive visits.
            pair = self.any(-self.any(v if (k-t) % 5 < 2 else -v
                                      for k, v in enumerate(row)) for t in CYCLE)
            return self.any((-zero(row), pair))

        near_x, near_y = zero(x), zero(y)
        joined = self.both(near_x, near_y)
        bridge = self.any((near_x, near_y))
        align_x, align_y = (self.xor(row[0], joined) for row in (x, y))
        aligned = self.both(align_x, align_y)

        # Start with the bridge contribution, then subtract all ten squares.
        acc = [-bridge, bridge, -1]
        for u in x+y:
            acc = [self.any((self.both(-u, acc[r]), self.both(u, acc[(r+1) % 3])))
                   for r in range(3)]

        def unit(u):
            return self.any((self.both(-u, acc[1]), self.both(u, acc[2])))

        valid = self.both(admissible(x), admissible(y))
        a, b = unit(x[0]), unit(y[0])
        self.observed = list(map(self.sym, (aligned, a, b, bridge)))
        passed = self.both(a, b)
        self.finish([valid, self.xor(aligned, passed)])
        if i == j == 0:
            # Falsely demand both identities from the left-hand agreement alone.
            self.broken = terms.neg(terms.conjoin(
                [self.sym(valid), self.sym(align_x), self.sym(-passed)]))


def evaluate(position, mask):
    i, j = position
    left = mask & 31
    right = (mask >> 5) & 31
    valid = {31, 7, 14, 28, 25, 19}
    x, y = left != 31, right != 31
    r, s = bool(left & (1 << i)), bool(right & (1 << j))
    ok = r == s == (not (x and y))
    total = int(x or y) - mask.bit_count()
    a, b = ((total-t) % 3 == 1 for t in (r, s))
    return left in valid and right in valid, ok != (a and b), ok, a, b, x or y


def readback(raw, cases):
    read, neg, split, full = decode(raw, cases)
    require([c.positions for c in cases] == list(product(CYCLE, repeat=2)), "placements")
    for c in cases:
        gate, mismatch = split(neg(c.goal))
        rows = [evaluate(c.positions, m) for m in range(1024)]
        require(all(not bad for valid, bad, *_ in rows if valid), "alignment equivalence")
        for t, column in zip([gate, mismatch, *c.observed], zip(*rows), strict=True):
            require(read(t) == sum(1 << m for m, v in enumerate(column) if v), "wire meaning")
        require(read(c.goal) == full, "identity")
    require(read(cases[0].broken) != full, "one-sided test must fail")


def main(um, bridge, dk, folder):
    direct, shared = folder / "direct", folder / "shared"
    cases = []
    transport = None

    def make(terms):
        nonlocal transport
        cases.extend(Joint(terms, i, j) for i, j in product(CYCLE, repeat=2))
        transport = Reindex(terms, ((cases[0].goal, c.goal, c.wires) for c in cases[1:]))
        return cases

    prove_laws(um, bridge, dk, direct, 4, make, readback, lambda cs: cs[0].broken)
    shared.mkdir()
    for name in ("join", "challenge.umd", "all.umd"):
        shutil.copy2(direct / name, shared / name)
    initial = cases[0]
    (shared / initial.n).mkdir()
    shutil.copy2(direct / initial.n / "proof.ump", shared / initial.n / "proof.ump")
    root = initial.terms.conjoin([c.goal for c in cases])
    require(initial.terms.dump(root) == (shared / "challenge.umd").read_bytes(), "same target")
    steps = link(bridge, dk, shared, [initial], root, derived=transport)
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
