"""Check the spacing law for marked rims and both short exceptions."""

from argparse import ArgumentParser
from pathlib import Path

from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from rim_floor import Rim


class Slot(Rim):
    """Two direct claims and three marked edges compete for one position."""

    def __init__(self, terms):
        super().__init__(terms, "slot")
        f = list(range(2, 9))  # spokes -1 through 5
        b = list(range(9, 12))  # marks at 0, 1, 2
        claims = [f[2], f[4], *b]
        rules = [-self.both(f[2], f[4]), -self.at_least(b, 2)]
        for i, bit in enumerate(b):
            rules.append(-self.both(bit, self.any(f[i:i+5])))
        domain = self.all_of(rules)
        excess = self.at_least(claims, 2)
        self.control = terms.neg(self.sym(self.both(self.all_of(rules[:-1]), excess)))
        self.tight = terms.neg(self.sym(self.both(domain, self.any(claims))))
        self.finish([domain, excess])


class Short(Rim):
    """Rotate a marked edge to 0,1. The five reserved positions are -1..3."""

    def __init__(self, terms, n):
        super().__init__(terms, "short" + str(n))
        f = list(range(2, 2+n))
        skip = self.all_of(-self.both(f[i-2], f[i]) for i in range(n))
        clear = -self.any([f[-1], *f[:4]])
        pair = self.all_of(-self.both(f[i-1], f[i]) for i in range(n))
        domain = self.all_of([clear, skip, pair]) if n == 8 else self.both(clear, skip)
        relaxed = self.both(clear, skip) if n == 8 else self.both(skip, -self.any([f[-1], *f[:3]]))
        excess = self.at_least(f, n-6)
        self.control = terms.neg(self.sym(self.both(relaxed, excess)))
        self.tight = terms.neg(self.sym(self.both(domain, self.at_least(f, n-7))))
        self.finish([domain, excess])


def obligations(code):
    bits = [(code >> i) & 1 for i in range(10)]
    f, b = bits[:7], bits[7:]
    clear = all(not flag or not any(f[i:i+5]) for i, flag in enumerate(b))
    yield clear and sum(b) <= 1 and f[2]+f[4] <= 1, f[2]+f[4]+sum(b) > 1
    for n in (8, 9):
        word = bits[:n]
        ok = not (word[-1] or any(word[:4]))
        for i in range(n):
            if word[i] and (word[i-2] or (n == 8 and word[i-1])):
                ok = False
        yield ok, sum(word) > n-7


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
        return [Slot(terms), Short(terms, 8), Short(terms, 9)]

    prove_laws(um, bridge, dk, folder, 4, cases, inspect, lambda laws: laws[0].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
