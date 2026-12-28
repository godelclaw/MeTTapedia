"""Bound the charge at a large vertex between two other large rim vertices."""

from argparse import ArgumentParser
from itertools import product
from pathlib import Path

from cyclic_fee import Budget, hexagon, shared, solar
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from rim_floor import Rim


class Flanks(Rim):
    above = Budget.above

    def __init__(self, terms, n):
        super().__init__(terms, "flanks" + str(n))
        # Position zero is the centre of the adjacent star. Its degree is free.
        # Flip the second flank from large to five for the negative control.
        p = list(range(2, n))
        big = [self.both(-b, 8+i) for i, b in enumerate(p)]
        p = [p[0], 14, *p[1:], -1]
        big = [big[0], -14, *big[1:], 1]
        six = [self.both(-p[i], -big[i]) for i in range(n)]
        flags = {"5": p, "6": six, "7": big}
        rows = []
        for i in range(n):
            j = (i+1) % n
            far = self.any([p[i-2], p[(j+1) % n]])
            group = {}

            def put(k, *tests):
                group.setdefault(k, []).append(self.all_of(tests))

            for l, r in product(flags, repeat=2):
                m, x = (l+r).count("7"), (l+r).count("6")
                gate = self.both(flags[l][i-1], flags[r][j])
                joint = 1 if m or not x else far if n == 7 else -1
                put(shared(m, x), gate, p[i], joint)
                put(solar(m, x), gate, p[i], -joint)
                put(hexagon(m, x), gate, six[i])
            rows.append(group)
            if n == 7:
                gap = self.all_of([p[i-1], -p[i], p[j]])
                rows.append({6: [-gap], 12: [self.both(gap, -far)]})
            else:
                rows.append({6: [self.all_of([p[i-1], big[i], p[j]])]})

        four = self.any(self.all_of(p[(i+j) % n] for j in range(4)) for i in range(n))
        domain = self.both(-14, -four) if n == 7 else -14
        limit = 155+42 if n == 7 else 240
        excess = self.above(rows, limit)
        other = -14 if n == 7 else 1
        self.control = terms.neg(self.sym(self.both(other, excess)))
        self.tight = terms.neg(self.sym(self.both(domain, self.above(rows, limit-1))))
        self.finish([domain, excess])


def direct(w):
    n = len(w)
    total = 0
    for i, c in enumerate(w):
        sides = w[i-1] + w[(i+1) % n]
        far = "5" in w[i-2] + w[(i+2) % n]
        sx = sides.count("6")
        h = sides.count("7")
        if c == "5":
            if h or not sx or (n == 7 and far):
                total += 18 if h == 2 else 39 if h else 35 if sx == 2 else 44
            else:
                total += 44+12*sx
        elif c == "6":
            total += 20+2*sx if not h else 16 if "5" not in sides else 12
        if sides == "55" and c != "5":
            if n == 7:
                total += -6 if far else 6
            elif c == "7":
                total += 6
    return total


def obligations(code):
    for n in (7, 8):
        s = "".join("5" if code >> i & 1 else "7" if code >> (6+i) & 1 else "6"
                    for i in range(n-2))
        w = s[0] + ("5" if code >> 12 & 1 else "7") + s[1:] + "7"
        ok = w[1] == "7" and (n == 8 or "5555" not in w*2)
        yield ok, direct(w) > (155 if n == 7 else 240)


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases, 20)
    # The operands have period 2^13. Check this too, covering all pad bits.
    period = (1 << (1 << 13))-1
    repeat = full // period
    expected = [[0, 0] for _ in cases]
    for code in range(1 << 13):
        for row, pair in zip(expected, obligations(code), strict=True):
            for i, value in enumerate(pair):
                row[i] |= value << code
    for case, (a, b) in zip(cases, expected, strict=True):
        x, y = parts(neg(case.goal))
        require(read(x) == a*repeat, case.n + " hypothesis")
        require(read(y) == b*repeat, case.n + " over budget")
        require(read(case.goal) == full, "rim implication")
        require(read(case.control) != full, case.n + " missing hypothesis")
        require(read(case.tight) != full, case.n + " tight bound")


def main(um, bridge, dk, folder):
    def cases(terms):
        return [Flanks(terms, n) for n in (7, 8)]

    prove_laws(um, bridge, dk, folder, 5, cases, inspect, lambda laws: laws[0].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
