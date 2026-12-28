"""Weighted rim bounds at an exposed seven and an isolated eight."""

from argparse import ArgumentParser
from itertools import product
from pathlib import Path

from edge_receipts import receipt
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from rim_floor import Rim


class Quote(Rim):
    """Compute each site's cost using only it and its two flanks."""

    def __init__(self, terms, exposed):
        super().__init__(terms, "exposed" if exposed else "isolated")
        size = 6 if exposed else 8
        bits = list(range(2, 2+size))
        # P stands for any pentagon. A fixed large vertex closes the path.
        sites = [{"P": i, "X": -i} for i in bits] + ([{"A": 1}] if exposed else [])
        rows = []
        for i in range(size):
            group = {}
            triple = sites[i-1], sites[i], sites[(i+1) % len(sites)]
            for left, y, right in product(*triple):
                flank = left + right
                x = flank.count("X")
                if y == "X":
                    k = 50 - 4*flank.count("A") - 8*x
                elif "A" in flank or not x:
                    k = 25 - 4*x
                else:
                    k = 12 if x == 1 else 0
                if k:
                    test = self.all_of([triple[0][left], triple[1][y], triple[2][right]])
                    group.setdefault(k, []).append(test)
            rows.append([(k, self.any(v)) for k, v in sorted(group.items())])
        cheap = -self.over(rows, 164 if exposed else 214)
        if exposed:
            def exact(word):
                return self.all_of(v if c == "5" else -v for v, c in zip(bits, word, strict=True))
            old = self.any([exact(w) for w in ("655655", "556556", "556655", "556555", "555655")])
            four = self.any([self.all_of(bits[j:j+4]) for j in range(3)])
            bend = self.any([exact(w) for w in ("556565", "565655", "555656", "656555")])
            missing = self.all_of([-old, -four, -bend])
            self.control = terms.neg(self.sym(self.all_of([cheap, -old, -four])))
        else:
            def has(pos):
                return self.any([self.all_of(bits[(i+j) % 8] for j in pos) for i in range(8)])
            missing = -self.any([has(pos) for pos in ((0, 1, 5), (0, 1, 4),
                                                       (0, 2, 4, 6), (0, 1, 3, 6))])
        self.finish([cheap, missing])


def obligations(code):
    for n in (6, 8):
        text = "".join("5" if code >> i & 1 else "6" for i in range(n))
        w = text.translate(str.maketrans("56", "PX")) + ("A" if n == 6 else "")
        total = 0
        for i, c in enumerate(w):
            sides = w[i-1]+(2*w)[i+1]
            if c == "P":
                c = "J" if "A" in sides or "X" not in sides else "S"
            total += {"S": 0, "J": 25, "A": 50, "X": 50}[c] + 4*receipt("A", c, sides)
        if n == 6:
            hit = "5555" in text or text in {
                "655655", "556556", "556655", "556555", "555655",
                "556565", "565655", "555656", "656555"
            }
        else:
            hit = any(all(u != "5" or text[(i+j) % 8] == "5" for j, u in enumerate(row))
                      for i in range(8) for row in ("55222522", "55225222", "52525252", "55252252"))
        yield total < 215, not hit


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases, 20)
    # The operands have period 2^8. Check this too, covering all pad bits.
    period = (1 << (1 << 8))-1
    repeat = full // period
    expected = [[0, 0] for _ in cases]
    for code in range(1 << 8):
        for row, pair in zip(expected, obligations(code), strict=True):
            for i, value in enumerate(pair):
                row[i] |= value << code
    for case, (a, b) in zip(cases, expected, strict=True):
        x, y = parts(neg(case.goal))
        require(read(x) == a*repeat, case.n + " hypothesis")
        require(read(y) == b*repeat, case.n + " alternatives")
        require(read(case.goal) == full, "rim implication")
    require(read(cases[0].control) != full, "omitting the bend repairs must fail")


def main(um, bridge, dk, folder):
    def cases(terms):
        return [Quote(terms, True), Quote(terms, False)]

    prove_laws(um, bridge, dk, folder, 5, cases, inspect, lambda laws: laws[0].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
