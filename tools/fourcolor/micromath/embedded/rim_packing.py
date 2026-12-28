"""Arithmetic of the independent-set and regular spanning subgraph arguments."""

from argparse import ArgumentParser
from pathlib import Path

from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from rim_floor import Rim


class Price(Rim):
    """Three bits for degree, five for cost and four for graph order."""

    def __init__(self, terms, name):
        super().__init__(terms, name)

        def ge(start, size, target):
            if target <= 0:
                return 1
            if target >= 1 << size:
                return -1
            flag = 1
            for i in range(size):
                bit = start + i
                flag = self.both(flag, bit) if target >> i & 1 else self.any([flag, bit])
            return flag

        def is_degree(d):
            return self.both(ge(2, 3, d), -ge(2, 3, d+1))

        def above(limit):
            return ge(5, 5, limit+1)

        def exceeds(row):
            return self.any([self.both(is_degree(d), above(limit))
                             for d, limit in enumerate(row)])

        # Degrees from five onward have zero allowance. The last three
        # selectors make the zero-cost case explicit.
        table = (23, 23, 17, 12, 6, 0, 0, 0)
        allowed = -exceeds(table)
        if name == "block":
            def bad(limit):
                return exceeds([limit // (d+1) for d in range(8)])
            self.finish([allowed, bad(51)])
            self.control = terms.neg(self.sym(self.both(allowed, bad(50))))
        elif name == "loss":
            self.finish([allowed, exceeds([n+6 for n in table[1:] + (0,)])])
        elif name == "regular":
            legal, over = [], []
            for d, extra in ((2, 0), (3, 6), (4, 18)):
                legal.append(self.both(is_degree(d), -ge(10, 4, d+6)))
                # For a fixed cost the result is monotone in graph order.
                for n in range(1, 16):
                    cap = (119 - extra * max(n-6, 0)) // n
                    over.append(self.all_of([is_degree(d), ge(10, 4, n), above(cap)]))
            self.finish([self.both(allowed, self.any(legal)), self.any(over)])
        else:
            raise ValueError(name)


def obligations(code):
    d, x, n = code & 7, (code >> 3) & 31, code >> 8

    def allowance(m):
        return 60 - (37 if m <= 1 else 43 if m == 2 else max(48, min(60, 30+6*m)))

    ok = x <= allowance(d)
    yield ok, (d+1)*x > 51
    yield ok, x > allowance(d+1) + 6
    price = max(0, 6*d - allowance(d))
    yield ok and 2 <= d <= 4 and n <= d+5, (
        2 <= d <= 4 and n*x + price*max(0, n-6) >= 120)


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases, 20)
    # The operands have period 4096. Check this too, covering all pad bits.
    period = (1 << 4096)-1
    repeat = full // period
    expected = [[0, 0] for _ in cases]
    for code in range(4096):
        for row, pair in zip(expected, obligations(code), strict=True):
            for i, value in enumerate(pair):
                row[i] |= value << code
    for case, (a, b) in zip(cases, expected, strict=True):
        x, y = parts(neg(case.goal))
        require(read(x) == a*repeat, case.n + " hypothesis")
        require(read(y) == b*repeat, case.n + " alternatives")
        require(read(case.goal) == full, "rim implication")
    require(read(cases[0].control) != full, "the bound of 50 must fail")


def main(um, bridge, dk, folder):
    def cases(terms):
        return [Price(terms, name) for name in ("block", "loss", "regular")]

    prove_laws(um, bridge, dk, folder, 5, cases, inspect, lambda laws: laws[0].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
