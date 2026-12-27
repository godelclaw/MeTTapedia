"""Ten two-colour moves on the rim of a six-six diamond.

Each bit marks membership in an arc between turns. Given the starting gap
and any geometrically admissible second gap, some choice of pair switches
fills the diamond or reaches a specified earlier word, up to symmetry.
"""

from argparse import ArgumentParser
from itertools import product
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


WORDS = {
    3: "01010123",
    7: "01010213",
    12: "01012023",
    17: "01012123",
    28: "01020203",
    32: "01021023",
    35: "01021213",
    36: "01021231",
    38: "01021301",
    41: "01021321",
    44: "01023023",
    46: "01023123",
}
PLAYS = (
    (36, 3, 2, None),
    (41, 1, 2, 36),
    (38, 2, 5, 41),
    (28, 2, 0, 38),
    (17, 2, 1, 3),
    (35, 3, 0, 17),
    (12, 2, 0, 35),
    (32, 3, 2, 12),
    (44, 2, 4, 32),
    (46, 3, 6, 7),
)


class Arc(Law):
    def __init__(self, terms, k, d, i, prev):
        super().__init__(terms, "arc" + str(k))
        self.play = (k, d, i, prev)
        row = tuple(map(int, WORDS[k]))
        arc = tuple(range(2, 10))
        turns = [self.xor(arc[j], arc[(j+1) % 8]) for j in range(8)]
        forbidden = [turns[j] for j in range(8) if row[j] ^ row[(j+1) % 8] == d]
        self.constraints = []
        self.threshold(turns, 2, 2)
        legal = [-arc[0], turns[i], -self.any(forbidden)] + self.constraints

        def fails(side):
            # A row after switching either pair or both inside the arc.
            switched = [arc[j] if side is None or (c in (0, d)) == side else -1
                        for j, c in enumerate(row)]

            def eq(j, a):
                if row[j] == a:
                    return -switched[j]
                return switched[j] if row[j] ^ d == a else -1

            def free(a, sites):
                return -self.any([eq(j, a) for j in sites])

            def fill(t, h):
                other = [a for a in range(4) if a not in (t, h)]
                tests = [free(t, (7, 0, 1)), free(h, (3, 4, 5))]
                for sites in ((5, 6, 7), (1, 2, 3)):
                    tests.append(self.any([free(a, sites) for a in other]))
                return -self.any([-v for v in tests])

            win = [fill(t, h) for t in range(4) for h in range(4) if t != h]
            if prev is not None:
                # A permutation exists exactly when the equality relations coincide.
                pairs = {}
                for a in range(8):
                    for b in range(a):
                        if row[a] == row[b]:
                            pairs[a, b] = -self.xor(switched[a], switched[b])
                        elif row[a] ^ row[b] == d:
                            pairs[a, b] = self.xor(switched[a], switched[b])
                        else:
                            pairs[a, b] = -1
                for start, step in product((0, 4), (1, -1)):
                    pat = [WORDS[prev][(start+step*j) % 8] for j in range(8)]
                    bad = [-p if pat[a] == pat[b] else p for (a, b), p in pairs.items()]
                    win.append(-self.any(bad))
            return -self.any(win)

        misses = [fails(side) for side in (None, True, False)]
        self.finish(legal + misses)
        self.control = terms.neg(terms.conjoin([self.sym(v) for v in misses]))


def expected(play, mask):
    k, d, i, prev = play
    w = tuple(map(int, WORDS[k]))
    active = {j for j in range(8) if (mask >> j) & 1}
    ends = {j for j in range(8) if (j in active) != ((j+1) % 8 in active)}
    legal = [0 not in active, i in ends, all(w[j] ^ w[(j+1) % 8] != d for j in ends),
             len(ends) >= 2, len(ends) <= 2]

    def names(row):
        return [row.index(c) for c in row]

    def win(row):
        if prev is not None:
            for a, b in product((0, 4), (1, -1)):
                if names([row[(a+b*j) % 8] for j in range(8)]) == names(WORDS[prev]):
                    return True
        u, c, e, s, r, q, a, b = row
        for t, h, x, y in product(range(4), repeat=4):
            if (t not in (b, u, c, h) and h not in (s, r, q)
                    and x not in (q, a, b, t, h) and y not in (c, e, s, t, h)):
                return True
        return False

    for side in (set(range(4)), {0, d}, set(range(4)) - {0, d}):
        legal.append(not win([c ^ d if j in active and c in side else c
                              for j, c in enumerate(w)]))
    return legal


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases)

    def inputs(t, n):
        if n == 1:
            return [read(t)]
        a, b = parts(t)
        return inputs(a, (n+1)//2) + inputs(b, n//2)

    replies = 0
    for law in cases:
        fields = inputs(neg(law.goal), len(law.constraints))
        count = 0
        for mask in range(256):
            row = expected(law.play, mask)
            for extra in range(4):
                bits = mask + 256*extra
                require([(m >> bits) & 1 for m in fields] == row, (law.n, mask))
            count += int(all(row[:5]))
        require(count and read(law.goal) == full, law.n)
        require(read(law.control) != full, "lost geometric condition")
        replies += count
    require(replies == 46, "gap count")


def main(um, bridge, dk, folder):
    def cases(terms):
        return [Arc(terms, *play) for play in PLAYS]

    prove_laws(um, bridge, dk, folder, 4, cases, inspect, lambda laws: laws[-1].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
