"""Selection and completion at a six-sided opening.

The first two laws concern existence of whole exterior matchings.
The last concerns the endpoint of one actual alternating path.
Geometry, the source of the support bits and the odd circuit test
are separate Lean obligations.
"""

from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


PAIRS = [(i, j) for i, j in combinations(range(6), 2) if 1 < j-i < 5]


class Selection(Law):
    def __init__(self, terms, k):
        super().__init__(terms, ("opposite", "fork", "finish")[k])
        require(len(terms.inputs) == 10 and len(PAIRS) == 9, "support bits")

        def all_of(bits):
            return -self.any([-b for b in bits])

        if k == 2:
            # The fourth position always switches. The other end lies
            # at exactly one of left, middle and right. Left and right
            # start covered, the middle starts exposed.
            x, y, z = 2, 3, 4
            at_least = self.any([x, y, z])
            at_most = -self.any([self.both(a, b) for a, b in combinations((x, y, z), 2)])
            ends = self.both(at_least, at_most)
            vacant = (x, -y, z)
            filled = self.any([all_of([u if i in s else -u for i, u in enumerate(vacant)])
                               for s in ((), (0, 1), (1, 2))])
            self.fields = [self.sym(i) for i in (ends, *vacant, filled)]
            self.finish([ends, -filled])
            return

        table = {p: n for n, p in enumerate(PAIRS, 2)}

        def pair(i, j):
            return table.get(tuple(sorted((i % 6, j % 6))), -1)

        rect = self.any([all_of([pair(j+a, j+b) for a in (0, 1) for b in (3, 4)])
                         for j in range(3)])
        bracket = [pair(j-1, j+1) for j in range(6)]
        opposite = self.any([self.both(bracket[j], bracket[j+3]) for j in range(3)])
        live = [self.any([pair(i, j) for i in range(6)]) for j in range(6)]
        idle = self.any([self.both(-live[j], -live[j+3]) for j in range(3)])
        fork = self.any([self.both(bracket[j], live[j]) for j in range(6)])
        result = self.any([idle, fork])
        self.fields = [self.sym(i) for i in (rect, opposite, idle, fork, result)]
        if k == 0:
            self.finish([rect, -opposite])
        else:
            self.finish([opposite, -result])
            self.broken = terms.neg(terms.conjoin([self.sym(rect), self.sym(-fork)]))


def readback(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    first, second, last = cases
    require(first.fields == second.fields, "same support inputs")
    rect, opposite, idle, fork, result = first.fields
    ends, *_, filled = last.fields
    for case, (p, q) in zip(cases, [(rect, opposite), (opposite, result),
                                   (ends, filled)], strict=True):
        a, b = parts(neg(case.goal))
        require(a == p and b == neg(q), "implication")
    a, b = parts(neg(second.broken))
    require(a == rect and b == neg(fork), "omitted idle case")
    vectors = list(map(read, first.fields + last.fields))
    for word in range(1024):
        pairs = [p for k, p in enumerate(PAIRS) if word & (1 << k)]
        used = {u for p in pairs for u in p}
        middle = {j for j in range(6)
                  if any(set(p) == {(j-1) % 6, (j+1) % 6} for p in pairs)}
        square = any(all(tuple(sorted((a, b))) in pairs
                         for a in (j, j+1) for b in ((j+3) % 6, (j+4) % 6))
                     for j in range(3))
        opp = any({i, i+3} <= middle for i in range(3))
        missing = any(not ({i, i+3} & used) for i in range(3))
        active = bool(middle & used)
        change = {i for i in range(3) if word & (1 << i)}
        holes = {1} ^ change
        check = [square, opp, missing, active, missing or active, len(change) == 1,
                 *(i in holes for i in range(3)), holes in (set(), {0, 1}, {1, 2})]
        require([(v >> word) & 1 for v in vectors] == check, "selection and path bits")
    require(all(read(s.goal) == full for s in cases), "selection laws")
    require(read(second.broken) != full, "isolated opposite pair is necessary")
    print("support tables with a rectangle but no fork",
          (read(second.broken) ^ full).bit_count() // 2)


def main(um, bridge, dk, folder):
    prove_laws(um, bridge, dk, folder, 4,
               lambda t: [Selection(t, k) for k in range(3)], readback, lambda cs: cs[1].broken)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
