"""Relative positions of two tight seven-links at their common edge."""


from argparse import ArgumentParser
from pathlib import Path

from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from rim_floor import Rim


class Reading(Rim):
    """High positions of a seven-link and a marked contact on that link."""

    def __init__(self, terms, name):
        super().__init__(terms, name)
        high = list(range(2, 9))

        def case(i):
            return self.all_of(bit if (i >> j) & 1 else -bit
                               for j, bit in enumerate((9, 10, 11)))

        def here(offset):
            return self.any(self.both(case(i), high[(i+offset) % 7]) for i in range(7))

        legal = self.both(self.any(
            self.all_of(high[(i+j) % 7] if j in (1, 4) else -high[(i+j) % 7]
                        for j in range(7)) for i in range(7)), here(0))
        if name == "expose":
            # The other high position is just before the new origin.
            ok = self.any(self.all_of([case(i)] + [
                high[(i+j+1+k) % 7] if j in (6, 6-k) else -high[(i+j+1+k) % 7]
                for j in range(7)]) for i in range(7) for k in (3, 4))
            self.control = terms.neg(self.sym(self.both(legal, -here(3))))
        elif name == "supply":
            ok = self.all_of(-here(j) for j in (1, 2, -1, -2))
        else:
            raise ValueError(name)
        self.finish([legal, -ok])


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    tables = [0, 0, 0]
    for code in range(1024):
        positions = [i for i in range(7) if (code >> i) & 1]
        contact = code >> 7
        eligible = len(positions) == 2 and positions[1] - positions[0] in (3, 4)
        rel = {(i-contact) % 7 for i in positions}
        legal = eligible and contact in positions
        ok = contact < 7 and rel in ({0, 3}, {0, 4})
        near = contact < 7 and bool(rel & {1, 2, 5, 6})
        for i, result in enumerate((legal, not ok, near)):
            tables[i] |= result << code
    for i, law in enumerate(cases, 1):
        a, b = parts(neg(law.goal))
        require((read(a), read(b)) == (tables[0], tables[i]), law.n + " operands")
        require(read(law.goal) == full, law.n)
    require(not (read(cases[0].control) >> 17 & 1), "one orientation is insufficient")


def main(um, bridge, dk, folder):
    def cases(terms):
        return [Reading(terms, name) for name in ("expose", "supply")]

    prove_laws(um, bridge, dk, folder, 4, cases, inspect, lambda laws: laws[0].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
