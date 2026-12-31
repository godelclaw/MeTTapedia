"""An explicit choice or a certificate of impossibility on a triangle.

Each pentagon has an optional private offer and the two neighbouring
shared offers. Tests for one, two and three requests are necessary
and sufficient. A possible offer at the opposite tip is always taken.
"""

from argparse import ArgumentParser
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


class Triangle(Law):
    def __init__(self, terms, shift):
        super().__init__(terms, f"at{shift}")
        order = [2 + 5*((i+shift) % 3) + k for i in range(3) for k in range(5)]
        self.rename = [self.sym(i) for i in order + list(range(17, 22))]

        def all_of(row):
            return -self.any(-x for x in row)

        tip, low, double, left, right = (order[k::5] for k in range(5))
        side = [self.any(pair) for pair in zip(low, double, strict=True)]
        only = [self.both(-tip[i], -side[i]) for i in range(3)]
        guards, chosen, proposed = [], [], []
        for i in range(3):
            j = (i+1) % 3
            guards += [
                self.any([tip[i], side[i-1], side[i]]),
                self.any([tip[i], tip[j], side[i-1], side[j], double[i], -side[i]]),
                self.any([*tip, side[j], -side[i-1], -side[i], double[i-1], double[i]]),
            ]
            back = all_of([side[i-1], -double[i], only[j]])
            go = self.both(side[i], -back)
            chosen.append((tip[i], self.both(-tip[i], -go), self.both(-tip[i], go)))
            proposed.append((-self.any([left[i], right[i]]), left[i],
                             self.both(-left[i], right[i])))

        def suitable(choices, i):
            t, a, b = choices[i]
            return all_of([
                self.any([-t, tip[i]]),
                self.any([-a, side[i-1]]),
                self.any([-b, side[i]]),
                self.any([-b, -choices[(i+1) % 3][1], double[i]]),
            ])

        good = [suitable(proposed, i) for i in range(3)]
        decision = suitable(chosen, 0)
        self.wires = [*guards, *good, *chosen[0], decision]
        # The next bit chooses a direction of the equivalence.
        self.finish([self.any([17, all_of(guards)]), self.any([17, -decision]),
                     self.any([-17, all_of(good)]), self.any([-17, -all_of(guards[:3])])])
        # Drop all tests involving the total of three requests.
        weak = all_of(g for i, g in enumerate(guards) if i % 3 != 2)
        self.broken = terms.neg(self.sym(self.both(weak, -decision)))


def direct(x, start):
    rows = [(x >> (5*((start+i) % 3))) & 31 for i in range(3)]
    tip = [a & 1 for a in rows]
    sides = [min(2, (a >> 1) & 3) for a in rows]
    proposed = [(0, 1, 2, 1)[a >> 3] for a in rows]
    guard, choices = [], []
    for i, t in enumerate(tip):
        j = (i+1) % 3
        guard += [t + sides[i-1] + sides[i] >= 1,
                  sides[i] != 1 or t + tip[j] + sum(sides) >= 2,
                  sides[i] != 1 or sides[i-1] != 1 or sum(tip) + sum(sides) >= 3]
        if t:
            choices.append(0)
        elif not sides[i] or (sides[i-1] and sides[i] == 1
                              and not tip[j] and not sides[j]):
            choices.append(1)
        else:
            choices.append(2)

    enough = (all(tip[i]+sides[i]+sides[i-1] >= 1 for i in range(3)) and
              all(tip[i]+tip[i-1]+sum(sides) >= 2 for i in range(3)) and
              sum(tip)+sum(sides) >= 3)
    require(all(guard) == enough, "total and subset capacities")

    def valid(row, i):
        if not (tip[i], sides[i-1], sides[i])[row[i]]:
            return False
        return row[i] != 2 or 1 + (row[(i+1) % 3] == 1) <= sides[i]

    trial = [valid(proposed, i) for i in range(3)]
    return [*guard, *trial, *(choices[0] == k for k in range(3)), valid(choices, 0)]


def readback(raw, cases):
    read, neg, parts, full = decode(raw, cases, 20)
    require(len(cases) == 3, "three origins")
    for start, case in enumerate(cases):
        expected = [direct(x, start) for x in range(1 << 15)]

        def column(row):
            data = bytearray(1 << 12)
            for x, bit in enumerate(row):
                data[x//8] |= int(bit) << (x % 8)
            return int.from_bytes(data * 32, "little")

        for literal, row in zip(case.wires, zip(*expected, strict=True), strict=True):
            val = read(case.symbols[abs(literal)]) ^ (full if literal < 0 else 0)
            require(val == column(row), f"choice or test {literal}")
        first, second = parts(neg(case.goal))
        clauses = (*parts(first), *parts(second))
        mask = int.from_bytes((bytes(4096)+bytes([255])*4096)*16, "little")
        require(tuple(map(read, clauses)) == (
            mask | column(all(r[:9]) for r in expected),
            mask | column(not r[-1] for r in expected),
            (mask ^ full) | column(all(r[9:12]) for r in expected),
            (mask ^ full) | column(not all(r[:3]) for r in expected),
        ), "selection and necessity")
        weak = [all(t for i, t in enumerate(r[:9]) if i % 3 != 2) and not r[-1]
                for r in expected]
        require(read(neg(case.broken)) == column(weak) != 0, "three-way obstruction")
        require(read(case.goal) == full, "law")


def main(um, bridge, dk, folder):
    direct, shared = folder / "direct", folder / "shared"
    cases = []
    transport = None

    def make(terms):
        nonlocal transport
        cases.extend(Triangle(terms, i) for i in range(3))
        transport = Reindex(terms, ((cases[0].goal, c.goal, c.rename) for c in cases[1:]))
        return cases

    prove_laws(um, bridge, dk, direct, 5, make, readback, lambda c: c[0].broken)
    shared.mkdir()
    for name in ("join", "challenge.umd", "all.umd"):
        shutil.copy2(direct / name, shared / name)
    first = cases[0]
    (shared / first.n).mkdir()
    shutil.copy2(direct / first.n / "proof.ump", shared / first.n / "proof.ump")
    root = first.terms.conjoin([c.goal for c in cases])
    require(first.terms.dump(root) == (shared / "challenge.umd").read_bytes(), "same target")
    steps = link(bridge, dk, shared, [first], root, derived=transport)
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
