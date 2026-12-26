"""An exchange law on a line of six ports.

Work by contradiction, with all five consecutive pairs absent.
One bit for each other unordered pair records simultaneous availability.
The first implication advances a pair by one position, the second rules
out advancing when every position has a partner.
"""

from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


PAIRS = [(i, j) for i, j in combinations(range(6), 2) if i+1 < j]


class Line(Law):
    def __init__(self, terms, k):
        super().__init__(terms, ("advance", "consecutive")[k])
        require(len(terms.inputs) == len(PAIRS) == 10, "six positions")
        table = {p: n for n, p in enumerate(PAIRS, 2)}

        def pair(i, j):
            return table.get((min(i, j), max(i, j)), -1)

        live = [self.any([pair(i, j) for j in range(6)]) for i in range(6)]
        exchanges, advances = [], []
        for (i, j), bit in table.items():
            following = pair(i+1, j)
            for other in range(6):
                if other not in (i, i+1, j):
                    # Exchange with a disjoint pair starting at i+1. Its
                    # only possible partner in {i,j} is j.
                    exchanges.append(self.any([-bit, -pair(i+1, other), following]))
            advances.append(self.any([-bit, -live[i+1], following]))

        def all_of(bits):
            return -self.any([-b for b in bits])

        exchange, advance, covered = map(all_of, (exchanges, advances, live))
        self.fields = [self.sym(i) for i in (exchange, advance, covered)]
        if k == 0:
            self.finish([exchange, -advance])
        else:
            self.finish([advance, covered])
            self.broken = terms.neg(self.fields[-1])


def readback(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    first, second = cases
    require(first.fields == second.fields, "one pair table")
    exchange, advance, covered = first.fields
    p, q = parts(neg(first.goal))
    require(p == exchange and neg(q) == advance, "exchange implies advance")
    require(parts(neg(second.goal)) == (advance, covered), "advance forbids coverage")
    require(neg(second.broken) == covered, "missing step")
    vectors = list(map(read, first.fields))
    for word in range(1024):
        pairs = [(i, j) for k, (i, j) in enumerate(PAIRS) if word & (1 << k)]
        used = {u for p in pairs for u in p}
        step = all((i+1, j) in pairs for i, j in pairs if i+1 in used)
        move = all((i+1, j) in pairs for i, j in pairs for e in pairs
                   if i+1 in e and set(e).isdisjoint((i, j)))
        require([(v >> word) & 1 for v in vectors] == [move, step, len(used) == 6],
                "exchange and coverage fields")
    require(all(read(s.goal) == full for s in cases), "line laws")
    require(read(second.broken) != full, "coverage alone is insufficient")
    print("spurious tables without exchange", (read(second.broken) ^ full).bit_count())


def main(um, bridge, dk, folder):
    prove_laws(um, bridge, dk, folder, 4,
               lambda t: [Line(t, k) for k in (0, 1)], readback, lambda cs: cs[1].broken)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
