"""Local charge transfer and the split fan at a seven-valent vertex."""

from argparse import ArgumentParser
from pathlib import Path

from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from rim_floor import Rim, floor


class Charge(Rim):
    def costs(self, p, big, i):
        """One enabled cost, or zero. The endpoints have cyclic neighbours."""
        a, b = i-1, (i+1) % len(p)
        pair = self.both(p[a], p[b])
        flank = self.any([p[a], p[b]])
        shared = self.any([big[a], big[b]])
        six = self.both(-p[i], -big[i])
        return [
            (10, self.any([big[i], self.both(six, pair)])),
            (9, self.both(six, shared)),
            (8, self.all_of([six, -shared, flank, -pair])),
            (6, self.all_of([six, -shared, -flank])),
            (5, self.both(p[i], self.any([pair, shared]))),
        ]


class Transfer(Charge):
    def __init__(self, terms):
        super().__init__(terms, "endpoints")
        p = [2, 3, 4]
        big = [self.both(-p[i], 5+i) for i in range(3)]
        six = [self.both(-a, -b) for a, b in zip(p, big)]

        def ge(n):
            if n <= 0:
                return 1
            if n > 15:
                return -1
            test = 1
            for i in range(4):
                bit = 8+i
                test = self.both(bit, test) if n >> i & 1 else self.any([bit, test])
            return test

        legal = self.all_of([self.any([-bit, ge(cost)])
                             for cost, bit in self.costs(p, big, 1)])
        end = self.both(-big[1], self.any([big[0], big[2]]))
        # Two outgoing transfers can cover the entire low-site target.
        recv = [self.both(six[1], p[i]) for i in (0, 2)]
        send = [self.both(p[1], six[i]) for i in (0, 2)]
        transfers = self.any([self.any(recv), self.any(send)])
        bad = [self.both(big[1], -ge(10))]
        for flag, surcharge in ((end, 5), (-end, 0)):
            base = 10+surcharge
            for guard, delta in (
                (-transfers, 0),
                (self.any(recv), 10),
                (self.all_of(recv), 20),
                (self.xor(*send), -10),
            ):
                bad.append(self.all_of([-big[1], flag, guard, -ge((base+delta+2)//3)]))
        self.finish([legal, self.any(bad)])


class Split(Charge):
    def __init__(self, terms):
        super().__init__(terms, "split")
        p = [-1] + list(range(2, 8))
        big = [1] + [self.both(-p[i], 7+i) for i in range(1, 7)]
        rows = [self.costs(p, big, i) for i in range(1, 7)]
        # The fixed large neighbour contributes ten. The thresholds increase
        # with the number of large neighbours, saturating at five.
        cheap = self.any([
            self.both(self.at_least(big[1:], n-1), -self.over(rows, limit-11))
            for n, limit in enumerate((43, 48, 54, 60), 2)
        ])
        hits = [self.all_of([p[i], p[i+1], -p[i+2], -big[i+2], p[i+3], p[i+4]])
                for i in (1, 2)]
        self.finish([cheap, -self.any(hits)])
        self.control = terms.neg(self.sym(self.both(cheap, -hits[0])))


def obligations(code):
    def degrees(n):
        return [5 if code >> i & 1 else 6 + ((code >> (n+i)) & 1) for i in range(n)]

    p, y, q = degrees(3)
    value = (code >> 6) & 15
    if y == 7:
        lower = 10
    elif y == 5:
        lower = 5 * (max(p, q) == 7 or p == q == 5)
    else:
        lower = 9 if max(p, q) == 7 else 6 + 2*(p == 5) + 2*(q == 5)
    end = y < 7 and max(p, q) == 7
    delta = sum(10*((x, y) == (5, 6)) - 10*((y, x) == (5, 6)) for x in (p, q))
    yield value >= lower, 3*value < 10 + 20*(y == 7) + 5*end + delta

    row = [7] + degrees(6)
    count = row.count(7)
    cheap = count >= 2 and floor(row) < (37, 37, 43, 48, 54, 60, 60, 60)[count]
    yield cheap, all(row[i:i+5] != [5, 5, 6, 5, 5] for i in (1, 2))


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
    require(read(cases[1].control) != full, "the second orientation matters")


def main(um, bridge, dk, folder):
    def cases(terms):
        return [Transfer(terms), Split(terms)]

    prove_laws(um, bridge, dk, folder, 5, cases, inspect, lambda laws: laws[1].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
