"""Reach a free colour or one of two reflection axes on a six-cycle.

Inputs fix the first two colours to 0 and 1. The next four colours
use two bits each. The opposing cut edge uses three further bits.
"""

from argparse import ArgumentParser
from itertools import permutations
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


# Each entry gives XOR difference, first cut gap, and root by second gap.
# The same rule works under the four symmetries preserving the two axes.
GUIDE = {
    "010123": (2, 3, "533-44"),
    "010231": (3, 2, "22-334"),
    "012032": (2, 0, "-1-00-"),
    "010213": (3, 0, "-10-0-"),
    "012103": (2, 0, "-11200"),
    "012132": (1, 1, "--20-0"),
    "010203": (1, 2, "---311"),
    "012013": (1, 1, "--2-00"),
}


def guide():
    rules = {}
    for text, (d, i, roots) in GUIDE.items():
        w = list(map(int, text))
        for shift, step in ((0, 1), (3, 1), (1, -1), (4, -1)):
            def site(t):
                return (shift+step*t) % 6

            def gap(t):
                return site(t if step == 1 else t+1)

            for palette in permutations(range(4)):
                p = [None]*6
                for t in range(6):
                    p[site(t)] = palette[w[t]]
                if p[:2] != [0, 1]:
                    continue
                reply = {gap(j): site(int(r)) for j, r in enumerate(roots) if r != "-"}
                rules.setdefault(tuple(p), (palette[0] ^ palette[d], gap(i), reply))
    require(len(rules) == 36, "normalized nonterminal words")
    return rules


class Axes(Law):
    def __init__(self, terms, rules, entry):
        super().__init__(terms, "select" if entry else "descend")
        require(len(terms.inputs) == 20, "two ten-bit input trees")
        row = [(-1, -1), (1, -1)] + [(i, i+1) for i in range(2, 10, 2)]

        def every(xs):
            return -self.any([-x for x in xs])

        def number(wires, value):
            return every(t if value >> i & 1 else -t for i, t in enumerate(wires))

        def same(a, b):
            return every(-self.xor(x, y) for x, y in zip(a, b, strict=True))

        def rank(w):
            def eq(i, j):
                return same(w[i % 6], w[j % 6])

            full = every(self.any([number(x, c) for x in w]) for c in range(4))
            done = self.any([-full] + [self.both(eq(i+1, i-1), eq(i+2, i-2)) for i in (0, 1)])
            last = self.any([self.both(eq(0, 2), eq(2, 4)), self.both(eq(1, 3), eq(3, 5)),
                             self.both(eq(0, 3), eq(1, 4))])
            first = self.any([self.both(eq(2, 5), self.any([eq(0, 3), eq(1, 4)]))]
                             + [self.both(eq(t, t+2), eq(t+1, t+3)) for t in range(6)])
            return [-done, self.both(-done, self.any([last, -first])), self.both(-done, last)]

        # Compute the strategy as a function of the input word alone.
        matches = {w: every(number(row[t], w[t]) for t in range(2, 6)) for w in rules}
        gap = [number((10, 11, 12), j) for j in range(6)]
        start = [self.any([m for w, m in matches.items() if rules[w][1] == i]) for i in range(6)]
        delta = [self.any([m for w, m in matches.items() if rules[w][0] & b]) for b in (1, 2)]

        def split(x):
            flags = [self.both(number(delta, d), t)
                     for d, t in enumerate((x[1], x[0], self.xor(*x)), 1)]
            return self.any(flags)

        tone = list(map(split, row))
        turns = [self.xor(tone[i], tone[(i+1) % 6]) for i in range(6)]
        old = rank(row)
        need = [every(-same(x, row[i-1]) for i, x in enumerate(row)), old[0]]
        if entry:
            ok = self.any([self.both(x, t) for x, t in zip(start, turns, strict=True)])
            self.finish(need + [-self.both(self.any(delta), ok)])
            return
        other = self.any([every([gap[j], -start[j], turns[j]]) for j in range(6)])
        roots = [self.any([self.both(m, gap[j]) for w, m in matches.items()
                           for j, r in rules[w][2].items() if r == k]) for k in range(6)]
        side = [self.xor(self.any(start[:k]), self.any(gap[:k])) for k in range(6)]

        def at_root(bits):
            return self.any([self.both(x, y) for x, y in zip(bits, roots, strict=True)])

        mask = [self.both(-self.xor(side[k], at_root(side)), -self.xor(tone[k], at_root(tone)))
                for k in range(6)]
        near = [self.any([roots[k-1], roots[k], roots[(k+1) % 6]]) for k in range(6)]
        short = every(self.any([-x, y]) for x, y in zip(mask, near, strict=True))
        moved = [[self.xor(x, self.both(t, d)) for x, d in zip(c, delta, strict=True)]
                 for t, c in zip(mask, row, strict=True)]
        new = rank(moved)
        lower = self.any([self.both(x, -y) for x, y in zip(old, new, strict=True)])
        self.finish(need + [other, -every([self.any(roots), short, lower])])
        loose = self.constraints[:2] + self.constraints[3:]
        self.weaker = terms.neg(terms.conjoin([self.sym(t) for t in loose]))


def cost(w):
    if len(set(w)) < 4 or any(w[i-1] == w[i+1] and w[i-2] == w[i+2] for i in (0, 1)):
        return 0
    if max(map(w.count, w)) == 3 or w[:2] == w[3:5]:
        return 3
    if w[2] == w[5] and (w[0] == w[3] or w[1] == w[4]):
        return 1
    if any(w[i] == w[i-2] and w[i-1] == w[i-3] for i in range(6)):
        return 1
    return 2


def expected(bits, rules):
    w = (0, 1) + tuple(bits >> k & 3 for k in (0, 2, 4, 6))
    j = bits >> 8
    proper = all(x != w[t-1] for t, x in enumerate(w))
    need = [proper, cost(w) > 0]
    if w not in rules:
        require(not all(need), "missing case")
        return need + [True], need + [False, True]
    d, i, roots = rules[w]

    def turn(t):
        return w[t] ^ w[(t+1) % 6] != d

    legal = j < 6 and j != i and turn(j)
    require(legal == (j in roots), "exact list of replies")
    success = False
    if legal:
        r = roots[j]
        arc = range(min(i, j)+1, max(i, j)+1)
        sites = {t for t, x in enumerate(w)
                 if (r in arc) == (t in arc) and x in (w[r], w[r] ^ d)}
        new = tuple(x ^ d if t in sites else x for t, x in enumerate(w))
        success = sites <= {(r-1) % 6, r, (r+1) % 6} and cost(new) < cost(w)
    return need + [not turn(i)], need + [legal, not success]


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases, width=20)

    def inputs(t, n):
        if n == 1:
            return [read(t)]
        a, b = parts(t)
        return inputs(a, (n+1)//2) + inputs(b, n//2)

    rules = guide()
    rows = [expected(bits, rules) for bits in range(2048)]
    for i, law in enumerate(cases):
        for j, col in enumerate(inputs(neg(law.goal), len(law.constraints))):
            want = sum(int(r[i][j]) << k for k, r in enumerate(rows))
            diff = col ^ (want * (full // ((1 << 2048) - 1)))
            require(not diff, (law.n, j, (diff & -diff).bit_length() - 1))
        require(read(law.goal) == full, law.n)
    require(read(cases[1].weaker) != full, "second turn control")


def main(um, bridge, dk, folder):
    rules = guide()

    def build(terms):
        return [Axes(terms, rules, flag) for flag in (True, False)]

    prove_laws(um, bridge, dk, folder, 5, build, inspect, lambda cases: cases[1].weaker)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
