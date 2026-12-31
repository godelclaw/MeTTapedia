"""Short direct arcs in a window or a small circle.

The first eight bits mark the spokes. The last two select a window of
five positions or a circle of seven or eight. Each call tests just
one orientation and origin of the input.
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


class Arc(Law):
    def __init__(self, terms, shift):
        super().__init__(terms, f"at{shift}")
        points = [2 + (shift+i) % 8 for i in range(8)]
        window, seven = 10, 11
        self.rename = [self.sym(i) for i in [*points, window, seven]]

        def all_of(row):
            return -self.any(-x for x in row)

        def three(row):
            a = b = c = -1
            for x in row:
                c = self.any([c, self.both(b, x)])
                b = self.any([b, self.both(a, x)])
                a = self.any([a, x])
            return c

        p = points
        short = self.both(-window, seven)
        wide = self.both(-window, -seven)
        self.premises = [
            self.both(window, three(p[:5])),
            all_of([short, p[0], self.any(p[2:6])]),
            all_of([wide, p[0], self.any(p[2:7]), three(p)]),
        ]

        # In a circle first try the two sides of the origin. On an eight
        # only the opposite slot can still be marked away from the origin.
        # Test that slot against the two neighbours of the origin.
        self.tests = []
        self.labels = []
        for d in (2, 3):
            def add(mode, size, i, j):
                self.labels.append((size, i, j, d))
                self.tests.append(all_of([mode, p[i], p[j]]))

            for i in range(5-d):
                add(window, 5, i, i+d)
            for mode, size in ((short, 7), (wide, 8)):
                add(mode, size, 0, d)
                add(mode, size, 0, size-d)
            if d == 3:
                add(wide, 8, 4, 1)
                add(wide, 8, 4, 7)

        self.chosen = []
        ready = 1
        for match in self.tests:
            self.chosen.append(self.both(ready, match))
            ready = self.both(ready, -match)
        premise = self.any(self.premises)
        self.finish([premise, -self.any(self.chosen)])
        short_only = self.any(t for t, label in zip(self.tests, self.labels, strict=True)
                              if label[-1] == 2)
        self.broken = terms.neg(self.sym(self.both(premise, -short_only)))


def readback(raw, cases):
    read, neg, parts, full = decode(raw, cases, 10)
    require(len(cases) == 8, "eight origins")
    for shift, case in enumerate(cases):
        def wire(lit):
            return read(case.symbols[abs(lit)]) ^ (full if lit < 0 else 0)

        checks = list(map(wire, case.tests))
        witnesses = list(map(wire, case.chosen))
        lhs, rhs = map(read, parts(neg(case.goal)))
        weakened = read(neg(case.broken))
        require(weakened and read(case.goal) == full, "three steps needed")
        for code in range(1024):
            size = 5 if code & 256 else 7 if code & 512 else 8
            marked = {i for i in range(size) if code >> ((i+shift) % 8) & 1}
            need = len(marked) >= 3
            if size > 5:
                need = (0 in marked and any(1 < i < size-1 for i in marked)
                        and len(marked) >= size-5)
            require((lhs >> code) & 1 == need, "precondition")
            hits = []
            for label, check in zip(case.labels, checks, strict=True):
                n, i, j, d = label
                gap = abs(i-j)
                require((gap if n == 5 else min(gap, n-gap)) == d in (2, 3),
                        "physical arc length")
                match = size == n and i in marked and j in marked
                require((check >> code) & 1 == match, "arc ends")
                hits.append(match)
            selected = [k for k, v in enumerate(witnesses) if v >> code & 1]
            require(selected == ([hits.index(True)] if any(hits) else []), "first valid pair")
            require((rhs >> code) & 1 == (not selected), "missing selection")
            if need:
                require(selected, "choice required")
            two = any(test and c[-1] == 2 for test, c in zip(hits, case.labels, strict=True))
            require((weakened >> code) & 1 == (need and not two), "radius two")
        word = (1 << shift) | (1 << ((shift+3) % 8)) | 512
        require(weakened >> word & 1, "two marks three apart on a seven")


def main(um, bridge, dk, folder):
    direct, shared = folder / "direct", folder / "shared"
    cases = []
    transport = None

    def make(terms):
        nonlocal transport
        cases.extend(Arc(terms, i) for i in range(8))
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
