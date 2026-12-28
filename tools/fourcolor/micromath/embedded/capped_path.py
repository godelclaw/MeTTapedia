"""Eliminate both ends of a three-vertex path and retain one common middle."""

from argparse import ArgumentParser
from pathlib import Path

from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from rim_floor import Rim


class PathJoin(Rim):
    """Four bits per list in path order, with outside constraints already applied."""

    def __init__(self, terms, name):
        super().__init__(terms, name)
        left, mid, right = range(2, 6), range(6, 10), range(10, 14)

        def project(side):
            return [self.any([x for k, x in enumerate(side) if k != j]) for j in range(4)]

        a, b = project(left), project(right)
        test = self.any([self.all_of([a[j], y, b[j]]) for j, y in enumerate(mid)])
        witness = self.any([self.all_of([x, y, z])
                            for i, x in enumerate(left)
                            for j, y in enumerate(mid)
                            for k, z in enumerate(right) if i != j and j != k])
        if name == "choose":
            self.finish([test, -witness])
            def one(side):
                return self.any([self.both(v, y) for v, y in zip(side, mid, strict=True)])
            unshared = self.both(one(a), one(b))
            self.control = terms.neg(self.sym(self.both(unshared, -witness)))
        elif name == "project":
            self.finish([witness, -test])
        else:
            raise ValueError(name)


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases, 20)
    repeat = full // ((1 << 4096)-1)
    condition = witness = 0
    for code in range(4096):
        a, b, c = [{i for i in range(4) if code >> (4*j+i) & 1} for j in range(3)]
        if any(a - {y} and c - {y} for y in b):
            condition |= 1 << code
        if any(b - {x, z} for x in a for z in c):
            witness |= 1 << code
    for case, (a, b) in zip(cases, [(condition, witness), (witness, condition)], strict=True):
        x, y = parts(neg(case.goal))
        require(read(x) == a*repeat, case.n + " hypothesis")
        require(read(y) == full ^ (b*repeat), case.n + " failure")
        require(read(case.goal) == full, "path implication")
    require(read(cases[0].control) != full, "two different middles must fail")


def main(um, bridge, dk, folder):
    def cases(terms):
        return [PathJoin(terms, name) for name in ("choose", "project")]

    prove_laws(um, bridge, dk, folder, 5, cases, inspect, lambda laws: laws[0].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
