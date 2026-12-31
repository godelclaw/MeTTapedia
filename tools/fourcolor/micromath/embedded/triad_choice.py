"""An exact three-arm colour test at a triangle of pentagons.

Each arm supplies the possible colours of its central vertex, after
the colours of the three shared neighbours have been fixed jointly.
If one shared colour repeats, it is excluded at all three centres.
Use the remaining three colours for every row. If the three shared
colours are distinct, each centre sees only two of them. Its list
lies in its own missing colour and the one common fourth colour.
The last bit distinguishes these two cases.
"""

from itertools import combinations, permutations, product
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


ORDERS = tuple(permutations(range(3)))


class Triad(Law):
    def __init__(self, terms, order):
        super().__init__(terms, "at" + "".join(map(str, order)))
        inputs = [[2 + 3*i + j for j in range(3)] for i in order]
        distinct = 11
        self.rename = [self.sym(k) for row in inputs for k in row] + [self.sym(distinct)]

        def all_of(row):
            return -self.any(-x for x in row)

        def contains_two(row):
            return self.any(self.both(x, y) for x, y in combinations(row, 2))

        # In the distinct case slot zero is private, slot one is common.
        # The third bit of each row then has no effect.
        separate = all_of([self.any(row[:2]) for row in inputs] +
                          [self.any([u[0], v[0]]) for u, v in combinations(inputs, 2)])
        singles = all_of(self.any(row) for row in inputs)
        pairs = all_of(contains_two([self.any(x) for x in zip(u, v, strict=True)])
                       for u, v in combinations(inputs, 2))
        union = all_of(self.any(col) for col in zip(*inputs, strict=True))
        together = self.both(singles, pairs)
        repeat = self.both(together, union)
        self.test = self.any([self.both(-distinct, repeat), self.both(distinct, separate)])

        # Choose the first complete witness in this arm order.
        self.options = []
        self.selected = []
        ready = 1

        def attempt(mode, indices):
            nonlocal ready
            ok = all_of([mode] + [row[j] for row, j in zip(inputs, indices, strict=True)])
            self.options.append(ok)
            self.selected.append(self.both(ready, ok))
            ready = self.both(ready, -ok)

        for choice in ORDERS:
            attempt(-distinct, choice)
        for choice in product(range(2), repeat=3):
            if sum(choice) <= 1:
                attempt(distinct, choice)

        self.success = self.any(self.selected)
        self.finish([self.any([self.test, self.success]), -self.both(self.test, self.success)])
        pairwise = all_of([-distinct, together, -self.success])
        self.broken = terms.neg(self.sym(pairwise))


def readback(raw, cases):
    read, neg, _, full = decode(raw, cases, 10)
    require(len(cases) == len(ORDERS), "every ordering of the arms")
    for case, order in zip(cases, ORDERS, strict=True):
        def wire(lit):
            return read(case.symbols[abs(lit)]) ^ (full if lit < 0 else 0)

        ok = list(map(wire, case.options))
        picked = list(map(wire, case.selected))
        test, success = wire(case.test), wire(case.success)
        weakened = read(neg(case.broken))
        require(weakened and read(case.goal) == full, "pair tests alone fail")
        for code in range(1024):
            bit = 1 << code
            distinct = bool(code & 512)
            offered = [{j for j in range(3) if code >> (3*i+j) & 1} for i in order]
            rows = offered
            if distinct:
                rows = [{i if t == 0 else 3 for t in s if t < 2}
                        for i, s in zip(order, offered, strict=True)]
            valid = [a for a in product(*rows) if len(set(a)) == 3]
            encoded = [False] * 10
            for a in valid:
                if distinct:
                    # No common colour or one owner in reverse row order.
                    encoded[9 - a.index(3) if 3 in a else 6] = True
                else:
                    encoded[ORDERS.index(a)] = True
            require([bool(v & bit) for v in ok] == encoded, "actual assignments")
            require([k for k, v in enumerate(picked) if v & bit] ==
                    ([encoded.index(True)] if valid else []), "one joint witness")
            require(bool(test & bit) == bool(success & bit) == bool(valid), "existence")
            local = all(rows) and all(len(a | b) >= 2 for a, b in combinations(rows, 2))
            require(bool(weakened & bit) == (not distinct and local and not valid),
                    "three-arm obstruction")
        require(weakened & (1 << 0o333), "three copies of the same two-colour list")


def main(um, bridge, dk, folder):
    direct, shared = folder / "direct", folder / "shared"
    cases = []
    transport = None

    def make(terms):
        nonlocal transport
        cases.extend(Triad(terms, order) for order in ORDERS)
        transport = Reindex(terms, ((cases[0].goal, c.goal, c.rename) for c in cases[1:]))
        return cases

    prove_laws(um, bridge, dk, direct, 4, make, readback, lambda c: c[0].broken)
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
