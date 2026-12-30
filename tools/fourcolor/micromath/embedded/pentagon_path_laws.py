"""Two local laws for paths of degree-five disagreements, at each orientation."""

import shutil
from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path

from compose import link
from layer_laws import Law
from midpoint import prove_laws
from pentagon_laws import wrong_projection
from phase_splice_law import decode
from port_laws import measure
from readback import require
from reindex import Reindex
from replay import rejected, verify


class LocalPath(Law):
    def __init__(self, terms, middle, offset):
        super().__init__(terms, ("through" if middle else "end") + str(offset))
        self.middle, self.offset = middle, offset
        v = [(i+offset) % 5 for i in range(5)]
        r = [2+i for i in v]
        p = [7+i for i in v]
        self.wires = [self.sym(i) for i in r+p]
        xor, both, any_of = self.xor, self.both, self.any

        if middle:
            # Marked neighbours 0 and 2. r[0] carries the queried palette,
            # r[1,3,4] are exterior palettes. p are shades of this one side.
            c = r[0]
            guards = [xor(r[3], r[4])]
            for a, b in [(0, 4), (0, 1), (2, 1), (2, 3)]:
                guards.append(any_of([xor(c, r[b]), xor(p[a], p[b])]))
            use = -xor(c, r[4])
            pick = any_of([both(use, p[0]), both(-use, p[2])])
            left, right = -xor(r[4], r[1]), -xor(r[1], r[3])
            bad = [-xor(left, right)]
            bad += [both(-xor(c, r[i]), -xor(pick, p[i])) for i in (1, 3, 4)]
            self.signals = [left, right, pick, *bad]
            reject = any_of(bad)
            self.finish([*guards, reject])
            if not offset:
                # Forget the old comparison across 0,1.
                self.broken = terms.neg(terms.conjoin(
                    [self.sym(v) for v in [*guards[:2], *guards[3:], reject]]))
        else:
            # The tip has one changed neighbour 0. Enter a component cut
            # between exterior slots 1 and 2. p now records the cut bits.
            guards = [xor(r[i], r[i+1]) for i in (1, 2, 3)]
            jump = [xor(p[i], p[(i+1) % 5]) for i in range(5)]
            other = [jump[i] for i in (0, 2, 3, 4)]
            guards += [jump[1], -any_of(both(i, j) for i, j in combinations(other, 2))]
            change = [xor(p[1], p[3]), xor(p[2], p[4])]
            bad = [xor(r[1], r[3]), xor(r[2], r[4]), -xor(r[1], r[4]), -any_of(change)]
            self.signals = [*jump, *change, *bad]
            self.finish([*guards, any_of(bad)])

    def evaluate(self, word):
        slots = [(i+self.offset) % 5 for i in range(5)]
        r = [(word >> i) & 1 for i in slots]
        p = [(word >> (5+i)) & 1 for i in slots]
        if self.middle:
            c = r[0]
            g = [r[3] != r[4], c != r[4] or p[0] != p[4], c != r[1] or p[0] != p[1],
                 c != r[1] or p[2] != p[1], c != r[3] or p[2] != p[3]]
            choices = [p[0], p[2]]
            pick = choices[int(r[4] != c)]
            side = [r[1] == r[4], r[1] == r[3]]
            bad = [sum(side) != 1] + [(r[i], p[i]) == (c, pick) for i in (1, 3, 4)]
            return [*g, any(bad)], [*side, pick, *bad]
        changes = [p[i] != p[(i+1) % 5] for i in range(5)]
        g = [r[1] != r[2], r[2] != r[3], r[3] != r[4], changes[1],
             sum(changes) - changes[1] <= 1]
        split = [p[1] != p[3], p[2] != p[4]]
        bad = [r[1] != r[3], r[2] != r[4], r[1] == r[4], not any(split)]
        return [*g, any(bad)], [*changes, *split, *bad]


def readback(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    require([(c.middle, c.offset) for c in cases] ==
            [(m, i) for i in range(5) for m in (True, False)], "all positions")

    def witness(t, row):
        if len(row) == 1:
            require(t == row[0], "literal")
        else:
            a, b = parts(t)
            k = (len(row)+1)//2
            witness(a, row[:k])
            witness(b, row[k:])

    def column(xs):
        return sum(int(x) << i for i, x in enumerate(xs))

    for case in cases:
        table = [case.evaluate(w) for w in range(1024)]
        for idx, row in enumerate([case.constraints, case.signals]):
            target = zip(*(e[idx] for e in table), strict=True)
            for x, expected in zip(row, target, strict=True):
                value = read(case.symbols[abs(x)]) ^ (full if x < 0 else 0)
                require(value == column(expected), "truth column")
        witness(neg(case.goal), [case.sym(x) for x in case.constraints])
        require(read(case.goal) == full, "law")
    weakened = column(not all(t[:2]+t[3:]) for t, _ in
                      (cases[0].evaluate(w) for w in range(1024)))
    require(read(cases[0].broken) == weakened != full, "missing incidence")


def main(um, bridge, dk, folder):
    direct, shared = folder / "direct", folder / "shared"
    cases = []
    transport = None

    def make(terms):
        nonlocal transport
        cases.extend(LocalPath(terms, m, i) for i in range(5) for m in (True, False))
        transport = Reindex(terms, ((cases[int(not t.middle)].goal, t.goal, t.wires)
                                    for t in cases[2:]))
        return cases

    prove_laws(um, bridge, dk, direct, 4, make, readback, lambda cs: cs[0].broken)
    shared.mkdir()
    for name in ("join", "challenge.umd", "all.umd"):
        shutil.copy2(direct / name, shared / name)
    for c in cases[:2]:
        (shared / c.n).mkdir()
        shutil.copy2(direct / c.n / "proof.ump", shared / c.n / "proof.ump")
    terms = cases[0].terms
    root = terms.conjoin([t.goal for t in cases])
    require(terms.dump(root) == (shared / "challenge.umd").read_bytes(), "same target")
    count = link(bridge, dk, shared, cases[:2], root, derived=transport)
    print(count, "linking instructions", verify(um, shared, shared / "all.ump"))
    rejected(um, direct / "broken", shared / "all.ump")
    wrong_projection(um, shared, count)
    for output in (direct, shared):
        measure(um, output)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for argument in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(argument, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
