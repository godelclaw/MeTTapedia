"""Four cyclic tests for tight neighbourhoods of large vertices."""

from argparse import ArgumentParser
from itertools import product
from pathlib import Path

from edge_receipts import receipt
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from rim_floor import Rim


class Link(Rim):
    """Expose one large neighbour or read an isolated link in full."""

    def __init__(self, terms, n, exposed):
        super().__init__(terms, ("open" if exposed else "closed") + str(n))
        count = n - int(exposed)
        p = list(range(2, 2+count))
        big = [self.both(-p[i], 8+i) if n == 7 else -1 for i in range(count)]
        six = [self.both(-p[i], -big[i]) for i in range(count)]
        if exposed:
            p.append(-1)
            six.append(-1)
            big.append(1)
        rows = []
        for i in range(count):
            j = (i+1) % n
            two = self.both(six[i-1], six[j])
            one = self.xor(six[i-1], six[j])
            none = self.both(-six[i-1], -six[j])
            far = self.any([p[i-2], p[(j+1) % n]]) if n == 7 else -1
            shared = self.any([big[i-1], big[j], none, far])
            group = {50: [big[i]]}
            for test, cost in ((none, 25), (one, 21), (two, 17)):
                group[cost] = [self.all_of([p[i], shared, test])]
            group[12] = [self.all_of([p[i], -shared, one])]
            choices = ((p, 0), (big, 4), (six, 8))
            for (l, a), (r, b) in product(choices, repeat=2):
                gate = self.all_of([six[i], l[i-1], r[j]])
                group.setdefault(50-a-b, []).append(gate)
            rows.append([(k, self.any(v)) for k, v in sorted(group.items())])

        def match(word, start=0):
            choices = {"5": p, "6": six, "7": big}
            return self.all_of(choices[c][(start+i) % n] for i, c in enumerate(word) if c != ".")

        def contains(*words):
            return self.any([match(w, i) for w in words for i in range(n)])

        limit = 175 if exposed else 225
        cheap = -self.over(rows, limit)
        if n == 7:
            four = contains("5555")
            arc = self.any([match(w) for w in (
                "655655", "556556", "556655", "556555", "555655",
                "556656", "656655", "566556", "655665")])
            tie = self.both(self.over(rows, limit-1), contains("5755755"))
            self.control = terms.neg(self.sym(self.all_of([cheap, -four, -arc])))
            hits = self.any([four, arc, tie])
        elif exposed:
            hits = self.any([contains(".555.555"), match("5555655"),
                             match("5565555"), match("5565655")])
        elif n == 8:
            hits = contains("55...5", "55..5", "5.5.5.5", "55.5..5", "5.5.5", "5.5..5")
        else:
            hits = contains("55..55", "55.55.55", "5.5.5.5")
        self.finish([cheap, -hits])


def obligations(code):
    """Read the actual cyclic costs independently of the threshold circuits."""
    for n, exposed in ((7, True), (8, True), (8, False), (9, False)):
        w = "".join("5" if code >> i & 1 else "7" if n == 7 and code >> (6+i) & 1 else "6"
                    for i in range(n-int(exposed))) + ("7" if exposed else "")
        tags = w.translate(str.maketrans("567", "PXA"))
        total = 0
        for i, c in enumerate(tags):
            sides = tags[i-1] + tags[(i+1) % n]
            far = n == 7 and "5" in w[i-2] + w[(i+2) % n]
            if c == "P":
                c = "J" if far or "A" in sides or "X" not in sides else "S"
            total += {"S": 0, "J": 25, "A": 50, "X": 50}[c] + 4*receipt("A", c, sides)
        if n == 7:
            hit = ("5555" in w*2 or w[:-1] in {
                "655655", "556556", "556655", "556555", "555655",
                "556656", "656655", "566556", "655665"
            } or (total >= 225 and "5755755" in w*2))
        elif exposed:
            hit = w[:-1] in {"5555655", "5565555", "5565655"} or any(
                all(w[(i+j) % n] == "5" for j in (1, 2, 3, 5, 6, 7)) for i in range(n))
        else:
            rows = ("55666566", "55665666", "56565656", "55656656", "56565666", "56566566")
            if n == 9:
                rows = ("556655666", "556556556", "565656566")
            hit = any(all(u != "5" or w[(i+j) % n] == "5" for j, u in enumerate(row))
                      for i in range(n) for row in rows)
        yield total <= 225, not hit


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases, 20)
    # The operands have period 2^12. Check this too, covering all pad bits.
    period = (1 << (1 << 12))-1
    repeat = full // period
    expected = [[0, 0] for _ in cases]
    for code in range(1 << 12):
        for row, pair in zip(expected, obligations(code), strict=True):
            for i, value in enumerate(pair):
                row[i] |= value << code
    for case, (a, b) in zip(cases, expected, strict=True):
        x, y = parts(neg(case.goal))
        require(read(x) == a*repeat, case.n + " hypothesis")
        require(read(y) == b*repeat, case.n + " alternatives")
        require(read(case.goal) == full, "rim implication")
    require(read(cases[0].control) != full, "omitting the tight links must fail")


def main(um, bridge, dk, folder):
    def cases(terms):
        return [Link(terms, n, exposed) for n, exposed in
                ((7, True), (8, True), (8, False), (9, False))]

    prove_laws(um, bridge, dk, folder, 5, cases, inspect, lambda laws: laws[0].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
