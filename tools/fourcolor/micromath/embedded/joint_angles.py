"""The shared pentagon and two high receivers, on ten free bits."""

from argparse import ArgumentParser
from pathlib import Path

from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from replay import rejected
from rim_floor import Rim


class Charge(Rim):
    def tally(self, constant, *groups):
        """Keep the operands of each numerical expression for exact readback."""
        return (constant, [(scale*cost, self.sym(bit)) for scale, rows in groups
                           for row in rows for cost, bit in row])


class Pentagon(Charge):
    """First bit marks a five. On the other sites the second bit marks a seven."""

    def __init__(self, terms, direct):
        super().__init__(terms, "pentagon")
        five = list(range(2, 7))*2
        seven = [self.both(-five[i], 7+i) for i in range(5)]*2
        other = [self.both(-five[i], -7-i) for i in range(5)]*2
        legal = -self.any(self.all_of(five[i:i+3]) for i in range(5))
        if direct:
            gaps = []
            omitted = []
            for i in range(5):
                # Charge for this site and its successor in either order.
                for j, k, x, y in ((i, i+1, i-1, i+2), (i+1, i, i+2, i-1)):
                    active = self.both(seven[j], other[k])
                    gaps += [[(2, self.both(active, five[x]))],
                             [(1, self.both(active, five[y]))]]
                # The complement of the fee in five units. The fee on a
                # seven never includes a triangle supplement.
                a, b = five[i-1], five[i+1]
                omitted.append([
                    (5, five[i]),
                    (3, self.all_of([seven[i], -a, -b])),
                    (2, self.both(-five[i], self.xor(a, b))),
                    (1, self.any([self.all_of([seven[i], a, b]),
                                  self.all_of([other[i], -a, -b])])),
                ])
            # expense + 12 <= intake + 6 iff expense + (25 - intake) <= 19.
            income = self.tally(25, (-1, omitted))
            self.excess = self.over(gaps, 4)
            self.short = self.over(gaps + omitted, 19)
            self.strict = self.over(gaps + omitted, 18)
        else:
            # The baseline 2 + number of flanks sums to 10 - 2*adjacent_pairs.
            # Each pair loses one unit at each of its ends. The extras on
            # an "other" slot are two for no flanks and one for two flanks.
            gaps, pairs, extras = [], [], []
            for i in range(5):
                a, b = five[i-1], five[i+1]
                pairs.append([(2, self.both(five[i], b))])
                for d in (-1, 1):
                    gaps.append([(2, self.all_of([five[i], seven[i+d], other[i+2*d]])),
                                 (1, self.all_of([five[i], other[i+d], seven[i+2*d]]))])
                extras.append([
                    (2, self.all_of([other[i], -a, -b])),
                    (1, self.all_of([other[i], a, b])),
                ])
            income = self.tally(10, (-1, pairs), (1, extras))
            self.excess = self.over(gaps, 4)

            # The separate cap on the expense means that only the first
            # four thresholds of the expense can affect the decision.
            def short(t):
                return self.any(self.all_of([self.over(pairs, 2*j-1), self.over(gaps, k-1),
                                             -self.over(extras, 2*j+k-t-1)])
                                for j in range(6) for k in range(5) if 2*j+k > t)

            self.short = short(4)
            self.strict = short(3)
        self.tallies = [self.tally(0, (1, gaps)), income]
        self.fields = [self.sym(x) for x in (self.excess, self.short, self.strict)]
        self.control = terms.neg(self.sym(self.both(legal, self.strict)))
        self.finish([legal, self.any([self.excess, self.short])])


class Receiver(Charge):
    """Bits mark the pentagons on the rim in cyclic order."""

    def __init__(self, terms, n, direct):
        super().__init__(terms, {8: "octagon", 9: "nonagon"}[n])
        p = list(range(2, 2+n))*2

        def has(pattern):
            return self.any(self.all_of(p[i+j] if digit == '5' else -p[i+j]
                                        for j, digit in enumerate(pattern)) for i in range(n))

        long_run = has("5"*(n-3))
        legal = self.both(-long_run, -has("555.555.") if n == 8 else 1)
        if direct:
            rows = []
            for i in range(n):
                a, b = p[i-1], p[i+1]
                accept = -p[i]
                if n == 8:
                    accept = self.all_of([accept, a, b, -self.both(p[i-3], p[i-2]),
                                          -self.both(p[i+2], p[i+3])])
                rows.append([
                    (5, self.all_of([p[i], a, b])),
                    (3, self.both(p[i], self.xor(a, b))),
                    (4, self.all_of([p[i], -a, -b])),
                    (1, accept),
                ])

            self.tallies = [self.tally(0, (1, rows))]

            def slack(k):
                return -self.over(rows, 5*n-k)
        else:
            # The slack below five per site is 4*A + B. Count every
            # non-five and the first five of every nonsingleton run in A.
            # B counts singletons and the gaps with no incoming unit.
            chunks, singles = [], []
            for i in range(n):
                a, b = p[i-1], p[i+1]
                chunks.append(self.any([-p[i], self.both(-a, b)]))
                single = self.all_of([p[i], -a, -b])
                if n == 8:
                    blocked = self.any([-a, -b, self.both(p[i-3], p[i-2]),
                                        self.both(p[i+2], p[i+3])])
                    single = self.any([single, self.both(-p[i], blocked)])
                singles.append(single)

            savings = [[(4, big), (1, unit)] for big, unit in zip(chunks, singles, strict=True)]
            self.tallies = [self.tally(5*n, (-1, savings))]

            def slack(k):
                return self.any(self.both(self.at_least(chunks, j),
                                          self.at_least(singles, max(k-4*j, 0)))
                                for j in range((k+3)//4 + 1) if k-4*j <= n)

        overflow = -slack(5*n-10*(n-6))
        self.fields = [self.sym(overflow)]
        if n == 8:
            payer = has("5555.55.")
            exact = self.both(slack(18), -slack(19))
            self.fields += [self.sym(payer), self.sym(exact)]
            bad = self.any([self.both(overflow, -payer), self.both(payer, -exact)])
            self.control = terms.neg(self.sym(self.both(legal, overflow)))
        else:
            bad = overflow
            self.control = terms.neg(self.sym(overflow))
        self.finish([legal, bad])


def figures(code):
    w = ''.join('5' if code >> i & 1 else '7' if code >> (i+5) & 1 else '8'
                for i in range(5))
    charge = intake = 0
    for i, size in enumerate(w):
        sides = (w[i-1] + w[(i+1) % 5]).count("5")
        if size == "7":
            intake += 2+sides
            for turn in (-1, 1):
                if w[(i+turn) % 5] == "8":
                    charge += 2*(w[(i-turn) % 5] == "5")
                    charge += w[(i+2*turn) % 5] == "5"
        if size == "8":
            intake += (4, 3, 5)[sides]
    yield [charge, intake], ("555" not in w+w, charge > 4 or charge+12 > intake+6,
           charge > 4, charge+12 > intake+6, charge+12 > intake+5)
    for n in (8, 9):
        ring = ''.join('5' if code >> i & 1 else '.' for i in range(n))*2
        total = 0
        for i in range(n):
            if ring[i] == '5':
                total += (4, 3, 5)[(ring[i-1]+ring[i+1]).count('5')]
            elif n == 9:
                total += 1
            elif ring[i-1] == ring[i+1] == '5':
                total += all(any(ring[i+j*d] == '.' for j in (2, 3)) for d in (-1, 1))
        if n == 8:
            payer = "5555.55." in ring
            legal = "55555" not in ring and "555.555." not in ring
            bad = total != 22 if payer else total > 20
            yield [total], (legal, bad, total > 20, payer, total == 22)
        else:
            yield [total], ("555555" not in ring, total > 30, total > 30)


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    expected = [[0]*(2+len(case.fields)) for case in cases]
    for code in range(1024):
        for case, row, (sums, pair) in zip(cases, expected, figures(code), strict=True):
            actual = [base + sum(c*((read(bit) >> code) & 1) for c, bit in terms)
                      for base, terms in case.tallies]
            require(actual == sums, f"{case.n} charge on {code}")
            require(len(row) == len(pair), "readback width")
            for i, value in enumerate(pair):
                row[i] |= value << code
    for case, (legal, bad, *fields) in zip(cases, expected, strict=True):
        x, y = parts(neg(case.goal))
        require(read(x) == legal, case.n + " hypotheses")
        require(read(y) == bad, case.n + " excess")
        require([read(t) for t in case.fields] == fields, case.n + " component tests")
        require(read(case.goal) == full, case.n + " implication")
        require(read(case.control) != full, case.n + " altered bound")


def main(um, bridge, dk, folder, direct):
    more = {}

    def cases(terms):
        return [Pentagon(terms, direct), Receiver(terms, 8, direct),
                Receiver(terms, 9, direct)]

    def controls(row):
        for case in row[1:]:
            more[case.n] = case.terms.dump(case.control)
        return row[0].control

    prove_laws(um, bridge, dk, folder, 4, cases, inspect, controls)
    for name, altered in more.items():
        broken = folder / ("broken-" + name)
        broken.mkdir()
        (broken / "challenge.umd").write_bytes(altered)
        rejected(um, broken, folder / "all.ump")
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    parser.add_argument("--direct", action="store_true", help="use site-by-site costs")
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output, args.direct)
