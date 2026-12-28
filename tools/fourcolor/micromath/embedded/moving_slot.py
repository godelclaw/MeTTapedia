"""Restore two moving positions against an arbitrary joint relation."""

from argparse import ArgumentParser
from pathlib import Path

from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from rim_floor import Rim


class Restore(Rim):
    """Bits 0..15 are the relation. Bits 16..19 give the two exterior colours."""

    def __init__(self, terms, name, apart=False):
        super().__init__(terms, name)

        def at(i, j):
            return 2 + 4*i + j

        def equals(lo, c):
            return self.both(lo if c & 1 else -lo, lo+1 if c & 2 else -lo-1)

        left = [equals(18, i) for i in range(4)]
        right = [equals(20, i) for i in range(4)]
        # Eliminate a position by trying the three nonzero palette differences.
        def move(c, accept):
            return self.any([accept(c ^ delta) for delta in (1, 2, 3)])

        rows = [[move(s, lambda j: at(i, j) if apart or i != j else -1)
                 for s in range(4)] for i in range(4)]
        restore = self.any([self.all_of([a, b, move(t, lambda i: rows[i][s])])
                            for t, a in enumerate(left) for s, b in enumerate(right)])
        joint = self.any([self.all_of([at(i, j), -a, -b])
                          for i, a in enumerate(left) for j, b in enumerate(right) if apart or i != j])
        if name == "restore":
            self.finish([restore, -joint])
            # Bad projection. The two sides can use different rows of the relation.
            def side(k):
                return self.any([self.both(at(i, j), -(a, b)[k])
                                 for i, a in enumerate(left) for j, b in enumerate(right)
                                 if apart or i != j])
            split = self.both(side(0), side(1))
            self.control = terms.neg(self.sym(self.both(split, -joint)))
        elif name == "move":
            self.finish([joint, -restore])
        else:
            raise ValueError(name)


def inspect(raw, cases, apart=False):
    read, neg, parts, full = decode(raw, cases, 20)
    # Read back each operand, including all 65,536 relations per pair of colours.
    truth = bytearray(1 << 17)
    for t in range(4):
        for s in range(4):
            allowed = sum(1 << (4*i+j) for i in range(4) for j in range(4)
                          if i != t and (apart or i != j) and j != s)
            base = (4*s+t) << 13
            for mask in range(1 << 16):
                if mask & allowed:
                    truth[base + (mask >> 3)] |= 1 << (mask & 7)
    expected = int.from_bytes(truth, "little")
    for case in cases:
        x, y = parts(neg(case.goal))
        require(read(x) == expected, case.n + " hypothesis")
        require(read(y) == full ^ expected, case.n + " failure")
        require(read(case.goal) == full, "restoration implication")
    if apart:
        # A shared replacement of colour 0 can allow the diagonal (1,1).
        require(expected >> (1 << 5) & 1, "common replacement")
    # With exterior (0,1) and allowed pairs (0,2),(2,1) each side can pass alone.
    code = (1 << 2) | (1 << 9) | (1 << 18)
    require(not (read(cases[0].control) >> code & 1), "independent choices must fail")


def main(um, bridge, dk, folder, apart=False):
    def cases(terms):
        return [Restore(terms, name, apart) for name in ("restore", "move")]

    prove_laws(um, bridge, dk, folder, 5, cases, lambda raw, laws: inspect(raw, laws, apart),
               lambda laws: laws[0].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    parser.add_argument("--apart", action="store_true",
                        help="leave any constraint between the two positions to the relation")
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output, args.apart)
