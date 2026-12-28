"""Check the overlapping rim count and the two octagon and parity implications."""

from argparse import ArgumentParser
from pathlib import Path

from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from rim_floor import Rim


class Last(Rim):
    """Two successive last positions and the first slot's private claim."""

    def __init__(self, terms):
        super().__init__(terms, "last")
        left, right, private = range(2, 5)
        apart = -self.both(left, right)
        clear = -self.both(private, self.any([left, right]))
        domain = self.both(apart, clear)
        bad = self.at_least([left, right, private], 2)
        self.control = terms.neg(self.sym(self.both(apart, bad)))
        self.tight = terms.neg(self.sym(self.both(domain, left)))
        self.finish([domain, bad])


class Eight(Rim):
    """Four unoriented distances exhaust the possible pairs."""

    def __init__(self, terms):
        super().__init__(terms, "eight")
        rim = list(range(2, 10))
        tests = [-self.any([self.both(rim[i], rim[i-d]) for i in range(8)])
                 for d in range(1, 5)]
        domain = self.all_of(tests)
        bad = self.at_least(rim, 2)
        self.control = terms.neg(self.sym(self.both(self.all_of(tests[:3]), bad)))
        self.tight = terms.neg(self.sym(self.both(domain, self.any(rim))))
        self.finish([domain, bad])


class Shortfall(Rim):
    """Truncate the number of non-pentagons at eight. Record two nonzero flags."""

    def __init__(self, terms):
        super().__init__(terms, "shortfall")
        value = list(range(2, 6))
        joint, spare = 6, 7
        seven = self.all_of([*value[:3], -value[-1]])
        domain = self.any([-seven, joint, spare])
        rows = [[(5 << i, bit)] for i, bit in enumerate(value)]
        rows += [[(2, joint)], [(1, spare)]]
        for j in range(1, 7):
            # One unit of exposure for each positive level of min(6, 7-a).
            test = 1
            for i, bit in enumerate(value):
                test = self.both(bit, test) if (8-j) >> i & 1 else self.any([bit, test])
            rows.append([(6, -test)])
        bad = -self.over(rows, 35)
        self.control = terms.neg(self.sym(self.both(seven, bad)))
        self.tight = terms.neg(self.sym(self.both(domain, -self.over(rows, 36))))
        self.finish([domain, bad])


def obligations(code):
    bits = [(code >> i) & 1 for i in range(10)]
    yield sum(bits[:2]) <= 1 and (not bits[2] or not any(bits[:2])), sum(bits[:3]) > 1
    rim = bits[:8]
    yield all(not (rim[i] and rim[j]) for i in range(8) for j in range(i)), sum(rim) > 1
    a = code % 16
    joint, spare = bits[4:6]
    loss = 5*a + 2*joint + spare
    yield a != 7 or joint or spare, 36-loss > 6*max(0, min(6, 7-a))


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
        return [Last(terms), Eight(terms), Shortfall(terms)]

    prove_laws(um, bridge, dk, folder, 4, cases, inspect, lambda laws: laws[0].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
