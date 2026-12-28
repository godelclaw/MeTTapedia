"""Disjoint shared sides of a five-cycle and their incidence costs."""

from argparse import ArgumentParser
from pathlib import Path

from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from rim_floor import Rim


class Sides(Rim):
    """Bit i marks the side from position i to i+1."""

    def __init__(self, terms, name):
        super().__init__(terms, name)
        e = list(range(2, 7))
        legal = -self.any([self.both(e[i-1], e[i]) for i in range(5)])
        rows = []
        for i in range(5):
            pair = self.any([e[i-1], e[i]])
            both = self.both(e[i-2], e[(i+1) % 5])
            rows.append([(1, pair), (2, self.both(-pair, -both)),
                         (4, self.both(-pair, both))])
        if name == "incidences":
            self.finish([legal, -self.over(rows, 7)])
            self.control = terms.neg(self.sym(self.both(legal, -self.over(rows, 8))))
        elif name == "two":
            self.finish([legal, self.over([[(1, b)] for b in e], 2)])
        else:
            raise ValueError(name)


def obligations(code):
    marked = {i for i in range(5) if code >> i & 1}
    ends = [v for i in marked for v in (i, (i+1) % 5)]
    free = set(range(5)).difference(ends)
    legal = len(ends) == len(set(ends))
    total = 5 + len(free)
    for i in free:
        if (i-2) % 5 in marked and (i+1) % 5 in marked:
            total += 2
    yield legal, total < 8
    yield legal, len(marked) > 2


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases, 20)
    # The operands have period 32. Check this too, covering all pad bits.
    period = (1 << 32)-1
    repeat = full // period
    expected = [[0, 0] for _ in cases]
    for code in range(32):
        for row, pair in zip(expected, obligations(code), strict=True):
            for i, value in enumerate(pair):
                row[i] |= value << code
    for case, (a, b) in zip(cases, expected, strict=True):
        x, y = parts(neg(case.goal))
        require(read(x) == a*repeat, case.n + " hypothesis")
        require(read(y) == b*repeat, case.n + " alternatives")
        require(read(case.goal) == full, "rim implication")
    require(read(cases[0].control) != full, "nine half-incidences must fail")


def main(um, bridge, dk, folder):
    def cases(terms):
        return [Sides(terms, name) for name in ("incidences", "two")]

    prove_laws(um, bridge, dk, folder, 5, cases, inspect, lambda laws: laws[0].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
