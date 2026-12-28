"""Heptagon receipts and the fifteen-unit transfer across a gap."""

from argparse import ArgumentParser
from pathlib import Path

from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from rim_floor import Rim


class Heptagon(Rim):
    """Two bits per slot. The second bit matters only at a pentagon."""

    def __init__(self, terms):
        super().__init__(terms, "heptagon")
        five = list(range(2, 9))*2
        lone = [self.both(five[i], 9+i) for i in range(7)]*2
        legal = -self.any([self.all_of(five[i:i+4]) for i in range(7)])
        rows = []
        for i in range(7):
            left, right = five[i-1], five[i+1]
            single = self.both(-left, -right)
            active = self.both(five[i], -lone[i])
            values = {k: [] for k in (4, 5, 6, 10, 11)}
            values[6].append(self.both(lone[i], single))
            values[10].append(self.all_of([active, left, right]))
            # At the end of a run, read the other side of the gap.
            for d in (-1, 1):
                end = self.all_of([active, five[i-d], -five[i+d]])
                j = i + 2*d
                values[10].append(self.both(end, -five[j]))
                values[4].append(self.both(end, lone[j]))
                values[5].append(self.all_of([end, five[j], -lone[j]]))
            # At a singleton take the larger permitted remainder.
            front = self.both(active, single)
            taken = -1
            for k, types in (
                (11, [lone[i-2], lone[i+2]]),
                (10, [five[i-2], five[i+2]]),
                (5, [-five[i-2], -five[i+2]]),
            ):
                offer = self.any([self.both(bit, -five[i+3*d]) if k != 5 else bit
                                  for bit, d in zip(types, (-1, 1))])
                values[k].append(self.all_of([front, -taken, offer]))
                taken = self.any([taken, offer])
            rows.append([(k, self.any(bits)) for k, bits in values.items()])
        bad = self.over(rows, 30)
        self.control = terms.neg(self.sym(bad))
        self.tight = terms.neg(self.sym(self.both(legal, self.over(rows, 29))))
        self.finish([legal, bad])


class Divide(Rim):
    """An endpoint and the next singleton recover at least fifteen."""

    def __init__(self, terms):
        super().__init__(terms, "divide")
        five, lone, back, solo, blocked = range(2, 7)
        # Each side reads its own copy of the facing vertex. A second
        # pentagon just beyond it would prevent the return payment.
        same = self.both(-self.xor(five, back), -self.both(five, self.xor(lone, solo)))
        open_gap = -self.both(back, blocked)
        legal = self.both(same, open_gap)
        first = [(10, -five), (4, self.both(five, lone)), (5, self.both(five, -lone))]
        second = [(5, -back), (11, self.all_of([back, solo, -blocked])),
                  (10, self.all_of([back, -solo, -blocked]))]
        bad = -self.over([first, second], 14)
        self.control = terms.neg(self.sym(self.both(open_gap, bad)))
        self.finish([legal, bad])


def obligations(code):
    w = [0 if not (code >> i & 1) else 2-(code >> (7+i) & 1) for i in range(7)]*2
    total = 0
    for i, p in enumerate(w[:7]):
        if not p:
            continue
        left, right = w[i-1], w[i+1]
        share = (10, 4, 5)
        if p == 1:
            total += 0 if left or right else 6
        elif left and right:
            total += 10
        elif left or right:
            total += share[w[i+2 if left else i-2]]
        else:
            total += max((15-share[w[i+2*d]] for d in (-1, 1)
                          if not w[i+2*d] or not w[i+3*d]), default=0)
    yield not any(all(w[i:i+4]) for i in range(7)), total > 30
    near = w[0] and 2-(code >> 1 & 1)
    far = w[2] and 2-(code >> 3 & 1)
    blocked = far and code & 16
    value = (10, 4, 5)[near] + (0 if blocked else (5, 11, 10)[far])
    yield near == far and not blocked, value < 15


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases, 20)
    repeat = full // ((1 << (1 << 14)) - 1)
    expected = [[0, 0] for _ in cases]
    for code in range(1 << 14):
        for row, pair in zip(expected, obligations(code), strict=True):
            for i, value in enumerate(pair):
                row[i] |= value << code
    for case, (a, b) in zip(cases, expected, strict=True):
        x, y = parts(neg(case.goal))
        require(read(x) == a*repeat, case.n + " hypothesis")
        require(read(y) == b*repeat, case.n + " failure condition")
        require(read(case.goal) == full, "payment implication")
        require(read(case.control) != full, case.n + " missing hypothesis")
    require(read(cases[0].tight) != full, "thirty is attained")


def main(um, bridge, dk, folder):
    def cases(terms):
        return [Heptagon(terms), Divide(terms)]

    prove_laws(um, bridge, dk, folder, 5, cases, inspect, lambda laws: laws[0].tight)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
