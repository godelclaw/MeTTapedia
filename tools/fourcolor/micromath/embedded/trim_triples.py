"""Check disjoint charges when trimming a triple on a large rim."""

from argparse import ArgumentParser
from pathlib import Path

from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from rim_floor import Rim


class Collect(Rim):
    """The middle of the five-site window must fund at most one payment."""

    def __init__(self, terms):
        super().__init__(terms, "collect")
        f = list(range(2, 7))
        p = list(range(7, 12))
        hits = [self.both(f[i], f[i+2]) for i in range(3)]
        common = [self.any([-p[i], f[i]]) for i in range(5)]
        for i, hit in enumerate(hits):
            common.append(self.any([-hit, self.both(f[i+1], -p[i+1])]))
            if i < 2:
                common.append(-self.both(hit, f[i+3]))
        basic = self.all_of(common)
        pairs = self.all_of(-self.all_of([h, p[i], p[i+2]]) for i, h in enumerate(hits))
        legal = self.both(basic, pairs)
        paid = [hits[1], self.both(hits[2], -p[2]), self.both(hits[0], p[0]), p[2], -f[2]]
        bad = self.at_least(paid, 2)
        self.control = terms.neg(self.sym(self.both(basic, bad)))
        self.tight = terms.neg(self.sym(self.both(legal, self.any(paid))))
        self.finish([legal, bad])


class Select(Rim):
    """Charge two units per dropped position and keep a pairwise spaced subset."""

    def __init__(self, terms):
        super().__init__(terms, "select")
        x, y, z, p, k, m = range(2, 8)
        hit = self.both(x, y)
        left = self.both(hit, -p)
        right = self.both(hit, p)
        kept = self.both(x, -y)
        next_kept = self.both(y, -z)
        first = self.both(self.any([-k, kept]), self.any([k, -kept]))
        second = self.both(self.any([-m, next_kept]), self.any([m, -next_kept]))
        legal = self.both(first, second)
        pay = [left, right, hit, k, k]
        bad = self.any([self.both(k, m), self.both(x, -self.at_least(pay, 2)),
                        self.both(-x, self.any(pay)), self.at_least(pay, 3)])
        self.control = terms.neg(self.sym(self.both(second, bad)))
        self.tight = terms.neg(self.sym(self.both(legal, self.at_least(pay, 2))))
        self.finish([legal, bad])


def obligations(code):
    bits = [(code >> i) & 1 for i in range(10)]
    f, p = bits[:5], bits[5:]
    hits = [f[i]*f[i+2] for i in range(3)]
    good = all(u <= v for u, v in zip(p, f, strict=True))
    for i, hit in enumerate(hits):
        if hit:
            good &= bool(f[i+1] and not p[i+1] and p[i]+p[i+2] <= 1 and
                         (i == 2 or not f[i+3]))
    yield good, hits[1] + hits[2]*(1-p[2]) + hits[0]*p[0] + p[2] > f[2]
    x, y, z, u, k, m = bits[:6]
    bill = x*y*(1-u) + x*y*u + x*y + 2*k
    yield k == x*(1-y) and m == y*(1-z), bool(k*m) or bill != 2*x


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
        return [Collect(terms), Select(terms)]

    prove_laws(um, bridge, dk, folder, 4, cases, inspect, lambda laws: laws[0].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
