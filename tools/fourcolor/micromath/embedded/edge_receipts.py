"""Balances across a triangulation edge and round a large vertex."""

from argparse import ArgumentParser
from itertools import product
from pathlib import Path

from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from rim_floor import Rim


def least(role, left, site, right):
    """Minimum receipt using degrees alone at the neighbouring positions."""
    m, x = (left == "A") + (right == "A"), (left == "X") + (right == "X")
    if role == "S":
        if site == "A":
            return -3 if x == 1 else 0
        if site == "X":
            return {(0, 0): 3, (0, 1): 2, (1, 1): 1}.get((m, x), 0)
    if role == "J":
        if site == "A":
            return x
        if site == "X" and m == 2:
            return -2
    if role == "X":
        if site == "A":
            return m + 2*x
        if site == "P":
            return {(0, 0): -3, (0, 1): -2, (1, 1): -1, (2, 0): 2}.get((m, x), 0)
    return 0


class Low(Rim):
    """Two flags per site. The first flag has precedence."""

    def __init__(self, terms, role):
        super().__init__(terms, {"S": "sole", "J": "other", "X": "six"}[role])
        n = 6 if role == "X" else 5
        p = list(range(2, n+2))
        a = [self.both(-p[i], n+2+i) for i in range(n)]
        x = [self.both(-p[i], -a[i]) for i in range(n)]
        bits = {"P": p, "X": x, "A": a}

        def at(i, word):
            return self.all_of(bits[c][(i+j) % n] for j, c in enumerate(word))

        def occurs(word):
            return self.any([at(i, word) for i in range(n)])

        two = self.at_least(a, 2)
        conditions = [self.any([-self.any(p), self.any(a)]), self.any([-occurs("PAP"), two])]
        if role == "S":
            conditions += [self.any(a), -two]
        if role == "X":
            conditions += [-occurs("PPXP"), -occurs("PXPP")]
        legal = self.all_of(conditions)
        # Shift the signed values by a fixed offset so that over() can
        # compare nonnegative costs. One triple applies at each position.
        cap = {"S": 3, "J": 2, "X": 4}[role]
        rows = []
        for i in range(n):
            charges = {}
            for word in product("PXA", repeat=3):
                score = cap - least(role, *word)
                if score:
                    charges.setdefault(score, []).append(at(i, word))
            rows.append([(k, self.any(v)) for k, v in sorted(charges.items())])
        negative = self.over(rows, n*cap)
        self.finish([self.both(legal, -occurs("PPP")), negative])
        if role == "S":
            self.control = terms.neg(self.sym(self.both(legal, negative)))


class Adjust(Rim):
    """The doubled receipt plus the net transfer between consecutive sites."""

    def __init__(self, terms):
        super().__init__(terms, "adjust")
        def eq(i, v):
            return self.all_of(k if v >> j & 1 else -k for j, k in enumerate((2+2*i, 3+2*i)))
        good, bad = [], []
        for l, y, r in product(range(4), repeat=3):
            triple = self.all_of(eq(i, v) for i, v in enumerate((l, y, r)))
            sides = (l, r)
            if y != 0 or 2 in sides:
                good.append(triple)
            x, m = sides.count(2), sides.count(3)
            gross = (6 if x == 1 else 0, -2*x, -2*m-4*x, 0)[y]
            tip = (5, 3, 0, 1)
            change = x*tip[y] - (tip[l]+tip[r] if y == 2 else 0)
            net = gross + change + (-10, 0, 10, 0)[y]
            exact = y in (1, 3) or l == r == 2-y
            if net < 0 or (net == 0 and not exact):
                bad.append(triple)
        self.finish([self.any(good), self.any(bad)])


def receipt(a, b, sides):
    def entry(u, v):
        m, x = sides.count("A"), sides.count("X")
        if u == "A":
            return {"S": 3*int(x == 1), "J": -x, "X": -m-2*x}.get(v, 0)
        if v != "X":
            return 0
        if u == "S":
            return (0 if x == 2 else 3-x) if m == 0 else int(x == 1)
        return -2*int(u == "J" and m == 2)
    return entry(a, b) - entry(b, a)


def obligations(code):
    for role, n in (("S", 5), ("J", 5), ("X", 6)):
        w = "".join("P" if code >> i & 1 else "A" if code >> (n+i) & 1 else "X"
                    for i in range(n))
        s, m = w+w, w.count("A")
        valid = ("P" not in w or m > 0) and ("PAP" not in s or m >= 2) and "PPP" not in s
        if role == "S":
            valid &= m == 1
        if role == "X":
            valid &= "PPXP" not in s and "PXPP" not in s
        amount = 0
        for i, c in enumerate(w):
            sides = w[i-1]+s[i+1]
            if c == "P":
                c = "J" if sides == "AA" else "S"
            amount += receipt(role, c, sides)
        yield valid, amount < 0
    l, y, r = ["SJXA"[(code >> i) & 3] for i in (0, 2, 4)]
    def share(a, b):
        return {"S": 5, "J": 3, "X": 0, "A": 1}[b] if a == "X" else 0
    net = 2*receipt("A", y, l+r) + sum(share(k, y)-share(y, k) for k in (l, r))
    net += 2*{"S": 0, "J": 5, "X": 10, "A": 10}[y] - (20 if y == "A" else 10)
    tight = (y != "X" or l == r == "S") and (y != "S" or l == r == "X")
    yield y != "S" or "X" in (l, r), net < 0 or (net == 0 and not tight)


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
    require(read(cases[0].control) != full, "omitting the three-pentagon repair must fail")


def main(um, bridge, dk, folder):
    def cases(terms):
        return [Low(terms, tag) for tag in "SJX"] + [Adjust(terms)]

    prove_laws(um, bridge, dk, folder, 5, cases, inspect, lambda laws: laws[0].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
