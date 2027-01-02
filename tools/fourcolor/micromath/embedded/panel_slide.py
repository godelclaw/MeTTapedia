"""Slide a pair of five-site panels around a decagon.

There are five unoriented cuts. The two initial colours must agree
in order to transfer a panel test by rotation. The control forgets
this shared colour and keeps every other bit of the construction.
"""

from argparse import ArgumentParser
from functools import reduce
from itertools import pairwise
from operator import and_, or_
from pathlib import Path
import shutil

from compose import link
from layer_laws import Law
from midpoint import prove_laws
from pentagon_laws import wrong_projection
from phase_splice_law import decode
from phase_width import columns
from port_laws import measure
from readback import require
from reindex import Reindex
from replay import rejected, verify


class Slide(Law):
    def __init__(self, terms, turn):
        super().__init__(terms, "slide" + str(turn))
        ring = [2 + (i + turn) % 10 for i in range(10)]
        self.rename = [self.sym(i) for i in ring + [v + 10 for v in ring]]

        def diff(i, j):
            return self.any([self.xor(i, j), self.xor(i+10, j+10)])

        def panel(sites):
            tests = [diff(sites[0], sites[-1])]
            for c in range(4):
                tests.append(self.any([
                    self.both(i if c & 1 else -i, (i+10) if c & 2 else -(i+10))
                    for i in sites]))
            return reduce(self.both, tests)

        proper = reduce(self.both, (diff(i, j) for i, j in pairwise(ring + ring[:1])))
        loop = ring + ring[:1]
        left, right = (self.both(proper, self.both(panel(loop[i:i+5]), panel(loop[i+5:i+10])))
                       for i in (0, 1))
        double = -diff(ring[0], ring[5])
        self.observe = (left, right, double)
        change = self.xor(left, right)
        self.finish([double, change])
        self.broken = terms.neg(self.sym(change))


def readback(raw, cases):
    read, neg, _, full = decode(raw, cases, 20)
    # One bit per labelled word. Reconstruct the four letter classes
    # directly from the two input trees, including improper words.
    bits = list(columns(20))
    letter = [[(bits[i] if c & 1 else full ^ bits[i]) &
               (bits[i+10] if c & 2 else full ^ bits[i+10])
               for i in range(10)] for c in range(4)]

    def equal(i, j):
        return reduce(or_, (row[i % 10] & row[j % 10] for row in letter))

    proper = reduce(and_, (full ^ equal(i, i+1) for i in range(10)))

    def split(k):
        good = proper
        for start in (k, k+5):
            good &= full ^ equal(start, start+4)
            for row in letter:
                good &= reduce(or_, (row[i % 10] for i in range(start, start+5)))
        return good

    for k, case in enumerate(cases):
        def wire(lit):
            return read(case.symbols[abs(lit)]) ^ (full if lit < 0 else 0)

        before, after, guard = split(k), split(k+1), equal(k, k+5)
        require(tuple(map(wire, case.observe)) == (before, after, guard), "panel predicates")
        require(before.bit_count() == 8400 and (before & guard).bit_count() == 3600,
                "number of labelled panel words")
        require(read(case.goal) == full, "aligned panel slide")
        require(read(neg(case.broken)) == before ^ after != 0, "alignment is essential")


def main(um, bridge, dk, folder):
    direct, shared = folder / "direct", folder / "shared"
    cases = []
    transport = None

    def make(terms):
        nonlocal transport
        cases.extend(Slide(terms, turn) for turn in range(5))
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
