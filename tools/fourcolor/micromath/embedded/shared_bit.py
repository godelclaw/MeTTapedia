"""Same-component switches and exact joins with a shared binary choice."""

from argparse import ArgumentParser
from pathlib import Path

from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from rim_floor import Rim


class Edge(Rim):
    """Translation by a common nonzero difference preserves its support."""

    def __init__(self, terms):
        super().__init__(terms, "support")

        def equal(x, y):
            return self.all_of([-self.xor(i, j) for i, j in zip(x, y, strict=True)])

        def plus(x, y):
            return [self.xor(i, j) for i, j in zip(x, y, strict=True)]

        x, y, d, s, t = [2, 3], [4, 5], [6, 7], 8, 9
        pair = equal(plus(x, y), d)
        basic = self.both(-equal(x, y), self.any(d))
        legal = self.both(basic, -self.both(pair, self.xor(s, t)))
        after = plus(plus(x, y), [self.both(bit, self.xor(s, t)) for bit in d])
        bad = self.any([-self.any(after), self.xor(pair, equal(after, d))])
        self.control = terms.neg(self.sym(self.both(basic, bad)))
        self.finish([legal, bad])


class Eliminate(Rim):
    """Two arbitrary binary relations, with one common bit in the middle."""

    def __init__(self, terms):
        super().__init__(terms, "common")

        def select(bit, zero, one):
            return self.any([self.both(-bit, zero), self.both(bit, one)])

        # H(x,u) = input 2+2*x+u. K(u,y) = input 6+2*u+y.
        left = [select(10, 2+u, 4+u) for u in range(2)]
        right = [select(11, 6+2*u, 7+2*u) for u in range(2)]
        weak = self.both(self.any(left), self.any(right))
        # Neither side can require the negation of the other's forced bit.
        legal = self.all_of([weak, self.any([left[0], right[1]]),
                            self.any([right[0], left[1]])])
        choose = self.any([-left[0], -right[0]])
        bad = -self.both(select(choose, *left), select(choose, *right))
        self.control = terms.neg(self.sym(self.both(weak, bad)))
        self.finish([legal, bad])


def obligations(code):
    x, y, d = [(code >> shift) & 3 for shift in (0, 2, 4)]
    s, t = [(code >> shift) & 1 for shift in (6, 7)]
    a, b = x ^ (s*d), y ^ (t*d)
    legal = x != y and d != 0 and ((x ^ y) != d or s == t)
    yield legal, a == b or ((x ^ y) == d) != ((a ^ b) == d)

    x, y = (code >> 8) & 1, code >> 9
    left = {u for u in range(2) if code & (1 << (2*x+u))}
    right = {u for u in range(2) if code & (1 << (4+2*u+y))}
    chosen = 0 if 0 in left & right else 1
    yield bool(left & right), chosen not in left or chosen not in right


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
        return [Edge(terms), Eliminate(terms)]

    prove_laws(um, bridge, dk, folder, 4, cases, inspect, lambda laws: laws[1].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
