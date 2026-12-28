"""Four-colour and two-colour choices in the flank invariant."""

from argparse import ArgumentParser
from pathlib import Path

from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from rim_floor import Rim


class Choice(Rim):
    """Five colours in two bits each."""

    def diff(self, u, v):
        return self.any([self.xor(u, v), self.xor(u+1, v+1)])


class Fourth(Choice):
    """Two vertices avoiding three distinct colours agree."""

    def __init__(self, terms):
        super().__init__(terms, "fourth")
        x, a, b, c, d = range(2, 12, 2)
        edges = [(x, a), (x, b), (a, b), (x, c), (a, c), (b, c), (x, d), (a, d), (b, d)]
        guards = [self.diff(i, j) for i, j in edges]
        bad = self.diff(c, d)
        self.control = terms.neg(self.sym(self.both(self.all_of(guards[:-1]), bad)))
        self.finish([self.all_of(guards), bad])


class Span(Choice):
    """A two-edge path stays inside a single pair of colours."""

    def __init__(self, terms):
        super().__init__(terms, "span")
        x, y, l, m, r = range(2, 12, 2)
        guards = [self.diff(x, y)] + [
            -self.both(self.diff(x, z), self.diff(y, z)) for z in (l, m, r)]
        guards.extend([self.diff(l, m), self.diff(m, r)])
        bad = self.diff(l, r)
        self.control = terms.neg(self.sym(self.both(self.all_of(guards[:-1]), bad)))
        self.finish([self.all_of(guards), bad])


def obligations(code):
    x, a, b, c, d = (code >> k & 3 for k in range(0, 10, 2))
    yield len({x, a, b}) == 3 and not {x, a, b}.intersection({c, d}), c != d
    yield x != a and {b, c, d} <= {x, a} and b != c and c != d, b != d


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    expected = [[0, 0] for _ in cases]
    for code in range(1 << 10):
        for row, pair in zip(expected, obligations(code), strict=True):
            for i, value in enumerate(pair):
                row[i] |= value << code
    for case, (legal, bad) in zip(cases, expected, strict=True):
        x, y = parts(neg(case.goal))
        require(read(x) == legal and read(y) == bad, case.n + " statement")
        require(read(case.goal) == full, case.n + " implication")
        require(read(case.control) != full, case.n + " omitted condition")


def main(um, bridge, dk, folder):
    def cases(terms):
        return [Fourth(terms), Span(terms)]

    prove_laws(um, bridge, dk, folder, 4, cases, inspect, lambda laws: laws[1].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
