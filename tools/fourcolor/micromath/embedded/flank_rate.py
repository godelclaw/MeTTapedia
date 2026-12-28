"""What a hexagon next to a pentagon saves on a rim with a large neighbour."""

from argparse import ArgumentParser
from pathlib import Path

from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from rim_floor import Rim


class Flank(Rim):
    """The last position is large and pays ten. Encode 5, 6, 7+ on the rest."""

    def __init__(self, terms, n):
        super().__init__(terms, "flank" + str(n))
        k = n-1
        p = list(range(2, 2+k)) + [-1]
        big = [self.both(-p[i], 2+k+i) for i in range(k)] + [1]
        x = [self.both(-p[i], -big[i]) for i in range(n)]
        rows = []
        for i in range(k):
            pair = self.both(p[i-1], p[i+1])
            shared = self.any([big[i-1], big[i+1]])
            flank = self.any([p[i-1], p[i+1]])
            next_hex = self.any([x[i-1], x[i+1]])
            rows.append([
                (10, self.any([big[i], self.all_of([x[i], flank, -next_hex])])),
                (9, self.all_of([x[i], flank, next_hex])),
                (8, self.both(x[i], -flank)),
                (5, self.both(p[i], self.any([pair, shared]))),
            ])
        low = -self.over(rows, 29)
        if n == 7:
            choices = [self.all_of(p[i] if c == "5" else x[i]
                                   for i, c in enumerate(row))
                       for row in ("655655", "556556", "556655", "556555", "555655")]
            self.finish([low, -self.any(choices)])
            self.control = terms.neg(self.sym(self.both(low, -self.any(choices[1:]))))
        else:
            self.finish([low, 1])


def obligations(code):
    for k in (6, 7):
        row = "".join("5" if code >> i & 1 else "7" if code >> (k+i) & 1 else "6"
                      for i in range(k))
        rim = "7" + row + "7"
        total = 10
        for i in range(1, k+1):
            y, sides = rim[i], rim[i-1]+rim[i+1]
            if y == "5":
                total += 5 if "7" in sides or sides == "55" else 0
            elif y == "7":
                total += 10
            else:
                total += 8 if "5" not in sides else 9 if "6" in sides else 10
        yield total < 40, row not in {"655655", "556556", "556655", "556555", "555655"}


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases, 20)
    # The operands have period 2^14. Check this too, covering all pad bits.
    period = (1 << (1 << 14))-1
    repeat = full // period
    expected = [[0, 0] for _ in cases]
    for code in range(1 << 14):
        for row, pair in zip(expected, obligations(code), strict=True):
            for i, value in enumerate(pair):
                row[i] |= value << code
    for case, (a, b) in zip(cases, expected, strict=True):
        x, y = parts(neg(case.goal))
        require(read(x) == a*repeat, case.n + " hypothesis")
        require(read(y) == b*repeat, case.n + " alternatives")
        require(read(case.goal) == full, "rim implication")
    require(read(cases[0].control) != full, "omitting one repair must fail")


def main(um, bridge, dk, folder):
    def cases(terms):
        return [Flank(terms, n) for n in (7, 8)]

    prove_laws(um, bridge, dk, folder, 5, cases, inspect, lambda laws: laws[0].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
