"""Check joint spacing and the two short arcs left by a five-position exclusion."""

from argparse import ArgumentParser
from pathlib import Path

from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from rim_floor import Rim


class Claims(Rim):
    """Two direct claims and two last visits can spend the same position."""

    def __init__(self, terms):
        super().__init__(terms, "claims")
        x, y, i, j = range(2, 6)
        pair = -self.both(x, y)
        last = -self.both(i, j)
        clear = -self.both(self.any([x, y]), self.any([i, j]))
        domain = self.all_of([pair, last, clear])
        bad = self.at_least([x, y, i, j], 2)
        self.control = terms.neg(self.sym(self.all_of([pair, last, bad])))
        self.tight = terms.neg(self.sym(self.both(domain, j)))
        self.finish([domain, bad])


class Arc(Rim):
    """A marked position rules out its two predecessors and two successors."""

    def __init__(self, terms, size):
        super().__init__(terms, "arc" + str(size))
        rim = list(range(2, 2+size))
        margin = -self.any(rim[:5])
        skip = -self.any([self.both(rim[i], rim[i+2]) for i in range(5, size-2)])
        domain = self.both(margin, skip)
        bad = self.at_least(rim, size-6)
        self.control = terms.neg(self.sym(self.both(margin, bad)))
        self.tight = terms.neg(self.sym(self.both(domain, self.at_least(rim, size-7))))
        self.finish([domain, bad])


def obligations(code):
    bits = [(code >> i) & 1 for i in range(10)]
    x, y, i, j = bits[:4]
    yield x+y <= 1 and i+j <= 1 and not ((x or y) and (i or j)), sum(bits[:4]) > 1
    for size in (9, 10):
        free = not any(bits[:5])
        arc = bits[5:size]
        yield free and all(not (u and v) for u, v in zip(arc, arc[2:])), sum(bits[:size]) > size-7


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    expected = [[0, 0] for _ in cases]
    for code in range(1 << 10):
        for row, pair in zip(expected, obligations(code), strict=True):
            for i, value in enumerate(pair):
                row[i] |= value << code
    for case, (a, b) in zip(cases, expected, strict=True):
        x, y = parts(neg(case.goal))
        require(read(x) == a, case.n + " hypothesis")
        require(read(y) == b, case.n + " over budget")
        require(read(case.goal) == full, "rim implication")
        require(read(case.control) != full, case.n + " missing hypothesis")
        require(read(case.tight) != full, case.n + " tight bound")


def main(um, bridge, dk, folder):
    def cases(terms):
        return [Claims(terms), Arc(terms, 9), Arc(terms, 10)]

    prove_laws(um, bridge, dk, folder, 4, cases, inspect, lambda laws: laws[0].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
