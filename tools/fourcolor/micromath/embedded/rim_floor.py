"""Short rim tests using the unused charge at a large vertex."""

from argparse import ArgumentParser
from functools import cache
from pathlib import Path

from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from rim_margin import Count


class Rim(Count):
    def all_of(self, row):
        return -self.any([-i for i in row])

    def over(self, rows, budget):
        """Each row contains mutually exclusive positive costs, default zero."""
        available = [sum(max(c for c, _ in row) for row in rows[i:])
                     for i in range(len(rows)+1)]

        @cache
        def exceed(i, k):
            if k < 0:
                return 1
            if k >= available[i]:
                return -1
            return self.any([exceed(i+1, k)] +
                            [self.both(bit, exceed(i+1, k-cost)) for cost, bit in rows[i]])
        return exceed(0, budget)


class Seven(Rim):
    """The exposed site is large. Two bits per other site encode 5, 6 or large."""

    def __init__(self, terms):
        super().__init__(terms, "exposed")
        p = list(range(2, 8)) + [-1]
        big = [self.both(-p[i], 8+i) for i in range(6)] + [1]
        rows = []
        for i in range(6):
            pair = self.both(p[i-1], p[i+1])
            flank = self.any([p[i-1], p[i+1]])
            shared = self.any([big[i-1], big[i+1]])
            six = self.both(-p[i], -big[i])
            rows.append([
                (10, self.any([big[i], self.both(six, pair)])),
                (9, self.both(six, shared)),
                (8, self.all_of([six, -shared, flank, -pair])),
                (6, self.all_of([six, -shared, -flank])),
                (5, self.both(p[i], self.any([pair, shared]))),
            ])
        # The exposed site already accounts for ten units.
        legal = -self.over(rows, 26)
        found = self.any([self.all_of(p[i] if c == "5" else self.both(-p[i], -big[i])
                                      for i, c in enumerate(row))
                          for row in ("655655", "556556", "556655", "556555", "555655")])
        self.finish([legal, -found])


class Isolated(Rim):
    """Three times the floor minus ten per position is 8A + 10I + 5T."""

    def __init__(self, terms, n):
        super().__init__(terms, "isolated" + str(n))
        p = list(range(2, 2+n))*2
        charges = [(self.both(-p[i], -p[i+1]),
                    self.all_of([-p[i], p[i+1], -p[i+2]]),
                    self.all_of(p[i:i+3])) for i in range(n)]

        def contains(pattern):
            return self.any([self.all_of(p[i+j] if tag == '5' else -p[i+j]
                                         for j, tag in enumerate(pattern) if tag != '.')
                             for i in range(n)])

        # Count each kind of window once, reusing the three thresholds.
        @cache
        def ge(j, count):
            return self.at_least([row[j] for row in charges], count)

        def above(limit):
            return self.any([
                self.all_of([ge(0, a), ge(1, i), ge(2, max(0, (limit-8*a-10*i)//5 + 1))])
                for a in range(limit//8+2) for i in range(max(1, (limit-8*a)//10+2))
            ])

        limit = 3*36 - 10*n
        cheap = -above(limit)
        ordinary = self.any([contains(pattern) for pattern in {
            8: ("55..5...", "55...5.."), 9: ("55..55...", "55.55.55."), 10: ()
        }[n]])
        pair = self.all_of([contains("5665"), cheap, above(limit-1)])
        triple = self.both(contains("65556"), above(limit-4)) if n == 10 else -1
        self.finish([cheap, -self.any([ordinary, pair, triple])])
        self.control = terms.neg(self.sym(self.all_of([cheap, -ordinary, -triple])))


def floor(d):
    def local(p, y, q):
        if y >= 7:
            return 10
        if y == 5:
            return 5 if max(p, q) >= 7 or p == q == 5 else 0
        if p == q == 5:
            return 10
        if max(p, q) >= 7:
            return 9
        return 6 + 2*(p == 5) + 2*(q == 5)
    return sum(local(d[i-1], y, d[(i+1) % len(d)]) for i, y in enumerate(d))


def obligations(code):
    five = [(code >> i) & 1 for i in range(10)]
    exposed = [5 if five[i] else 6 + ((code >> (6+i)) & 1) for i in range(6)]
    hit = int("".join(map(str, exposed))) in (655655, 556556, 556655, 556555, 555655)
    yield floor(exposed+[7]) <= 36, not hit
    for n in (8, 9, 10):
        d = [6-x for x in five[:n]]
        cost = floor(d)
        found = False
        for i in range(n):
            r = d[i:]+d[:i]
            if n == 8:
                found |= r[:2] == [5, 5] and 5 in r[4:6]
            if n == 9:
                found |= r[:2] == r[4:6] == [5, 5] or r[0::3] == r[1::3] == [5]*3
            found |= r[:4] == [5, 6, 6, 5] and cost == 36
            found |= n == 10 and r[:5] == [6, 5, 5, 5, 6] and cost >= 35
        yield cost <= 36, not found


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
        require(read(x) == a*repeat, case.n + " degree floor")
        require(read(y) == b*repeat, case.n + " alternatives")
        require(read(case.goal) == full, "rim implication")
    require(read(cases[1].control) != full, "the double hexagon matters")


def main(um, bridge, dk, folder):
    def cases(terms):
        return [Seven(terms), *(Isolated(terms, n) for n in (8, 9, 10))]

    prove_laws(um, bridge, dk, folder, 5, cases, inspect, lambda laws: laws[1].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
