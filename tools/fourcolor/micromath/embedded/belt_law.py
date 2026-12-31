"""An adaptive three-request join and a two-request adversary on a six by six belt.

Positions are cyclic from zero. Opposite means equality three steps
apart. Triangle means three distinct names at alternate positions.
Each reply is an arbitrary proper rim word in its own colour frame.
"""

from argparse import ArgumentParser
from itertools import permutations
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from strand_laws import broken_join


PALETTE = range(4)
SITES = range(6)
FRAMES = tuple(permutations(PALETTE))


def name(k):
    return tuple(1 if k == j else -1 for j in PALETTE)


class Game(Law):
    def __init__(self, terms, label):
        super().__init__(terms, label)
        require(len(terms.inputs) == 10, "ten independent inputs")

    def every(self, tests):
        return -self.any(-f for f in tests)

    def equal(self, a, b):
        return self.any(self.both(u, v) for u, v in zip(a, b, strict=True))

    def proper(self, x):
        return self.every(-self.equal(x[i-1], x[i]) for i in SITES)

    def fit(self, x, y):
        return self.every(-self.equal(x[j % 6], y[i]) for i in SITES for j in (i, i+1))

    def select(self, bit, a, b):
        return tuple(self.any([self.both(-bit, u), self.both(bit, v)])
                     for u, v in zip(a, b, strict=True))

    def bits(self, *indices):
        return [self.every(t if (word >> j) & 1 else -t for j, t in enumerate(indices))
                for word in range(1 << len(indices))]

    def alternate(self, a, b, c):
        return [name(0), self.select(a, name(2), name(3)),
                name(1), self.select(b, name(0), name(3)),
                name(2), self.select(c, name(1), name(3))]

    def relabel(self, x, p):
        return [tuple(colour[p.index(k)] for k in PALETTE) for colour in x]

    def tests(self, x, y, frames):
        return [self.fit(self.relabel(x, p), y) for p in frames]


class Strategy(Game):
    def __init__(self, terms, full):
        super().__init__(terms, "adaptive")
        # First Y has a triangle on its even sites. In the mixed case,
        # rotate by an even offset to put an opposite pair at 1 and 4.
        a, b, c = 2, 3, 4
        period, flat = -self.any([a, b, c]), self.every([a, b, c])
        turn = [-a, self.both(a, -b), self.both(a, b)]
        flags = [self.any(self.both(f, (a, b, c)[(i+j) % 3])
                          for j, f in enumerate(turn)) for i in range(3)]
        self.first = self.alternate(*flags)
        # The second request is a triangle on odd X if Y is periodic.
        # Otherwise ask for X0=X3, in the rotated coordinates. The two
        # remaining sites take distinct values in {1,2,3}.
        t = self.alternate(5, 6, 7)
        k = self.bits(5, 6)
        k = [self.any([k[0], k[3]]), k[1], k[2]]
        u = (-1, *k)
        v = self.select(7, (-1, k[2], k[0], k[1]), (-1, k[1], k[2], k[0]))
        x = [name(0), name(1), name(2), name(0), u, v]
        self.left = [self.select(period, x[i], t[i-1]) for i in SITES]
        # Only a flat first reply and a four-colour second reply require
        # another Y. Forget the first Y and its whole colouring in this case.
        self.third = self.both(flat, self.any([u[3], v[3]]))
        r = [name(1), name(0), self.bits(8, 9), self.bits(10, 11), name(0), name(2)]
        self.right = [self.select(self.third, self.first[i], r[i]) for i in SITES]
        valid = self.any([-self.third, self.proper(r)])
        # In a mixed reply and in the last query X0 goes to Y1.
        self.frames = [(1, 2, 0, 3), (2, 1, 0, 3), (2, 1, 3, 0), (2, 3, 0, 1)]
        self.frames += [p for p in FRAMES if p[0] == 0 and p[1] != 1]
        if full:
            self.frames = FRAMES
        self.trials = self.tests(self.left, self.right, self.frames)
        self.finish([valid, self.any([-self.proper(self.left), -self.proper(self.right),
                                     -self.any(self.trials)])])
        # Suppressing the third request gives a false challenge.
        early = self.tests(self.left, self.first, self.frames)
        self.broken = terms.neg(terms.conjoin([self.sym(valid), self.sym(-self.any(early))]))


class Obstruction(Game):
    def __init__(self, terms):
        super().__init__(terms, "obstruction")
        # First request normalized to index 0. For a triangle reply with
        # one name at all odd sites, then use a wide second reply.
        # For an equality reply with a reflected word, then use a period.
        wide = [name(i) for i in (0, 1, 2, 0, 1, 3)]
        shift = self.bits(3, 4, 5)
        self.left = [self.select(2, name(i), name(j))
                     for i, j in zip((0, 1, 2, 0, 2, 1), (0, 3, 1, 3, 2, 3), strict=True)]
        self.right = []
        for i in SITES:
            y = tuple(self.any(self.both(f, wide[(i-j) % 6][k])
                               for j, f in enumerate(shift)) for k in PALETTE)
            self.right.append(self.select(2, name(i % 3), y))
        # An arbitrary bijection, not just the strategy's candidate frames.
        self.perm = [self.bits(i, i+1) for i in (6, 8, 10)]
        self.perm.append(tuple(-self.any(p[k] for p in self.perm) for k in PALETTE))
        valid = self.every(-self.equal(self.perm[i], self.perm[j])
                           for i in range(3) for j in range(i))
        x = [tuple(self.any(self.both(x[i], self.perm[i][k]) for i in PALETTE)
                   for k in PALETTE) for x in self.left]
        self.finish([valid, self.fit(x, self.right)])


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    upper, lower = cases
    fronts = [parts(neg(c.goal)) for c in cases]
    require(all(read(c.goal) == full for c in cases), "joined strategy and obstruction")

    def fit(x, y, p):
        return all(y[i] not in (p[x[i]], p[x[(i+1) % 6]]) for i in SITES)

    def proper(x):
        return all(x[i] != x[i-1] for i in SITES)

    def equal(x, j):
        return x[j] == x[(j+3) % 6]

    def triangle(x, j):
        return len({x[(j+2*i) % 6] for i in range(3)}) == 3

    def turn(w, j):
        return w[j:] + w[:j]

    visited = set()
    for word in range(1024):
        def rawbit(t):
            return bool((read(t) >> word) & 1)

        def bit(case, j):
            return rawbit(case.symbols[abs(j)]) != (j < 0)

        def rim(case, row):
            names = [[i for i in PALETTE if bit(case, v[i])] for v in row]
            require(all(len(s) == 1 for s in names), "exactly one name")
            return [s[0] for s in names]

        def triple(v):
            return [0, 3 if v & 1 else 2, 1, 3 if v & 2 else 0, 2, 3 if v & 4 else 1]

        first = triple(word)
        j = next((i for i in (0, 2, 4) if equal(first, i+1)), 4)
        y = turn(first, j)
        frame = [y[0], y[2], y[4], 3]
        y = [frame.index(v) for v in y]
        require(y == rim(upper, upper.first), "normalized first reply")
        x = rim(upper, upper.left)
        if word % 8 == 0:
            require(x == turn(triple(word >> 3), 5), "second triangle")
        else:
            require(x[:4] == [0, 1, 2, 0] and proper(x), "second equality")
        again = word % 8 == 7 and len(set(x)) == 4
        require(again == bit(upper, upper.third), "third query")
        if again:
            y = [1, 0, word >> 6 & 3, word >> 8, 0, 2]
        require(y == rim(upper, upper.right), "selected right reply")
        require(rawbit(fronts[0][0]) == proper(y), "guard on the active reply")
        hit = [fit(x, y, p) for p in upper.frames]
        require(all(p in FRAMES for p in upper.frames), "only bijections")
        require(hit == [bit(upper, i) for i in upper.trials], "all twelve crossing edges")
        require(rawbit(fronts[0][1]) == (not (proper(x) and proper(y) and any(hit))),
                "joint failure event")
        if proper(y):
            visited.add((word % 8, tuple(x), tuple(y)))
        early = not any(fit(x, rim(upper, upper.first), p) for p in FRAMES)
        require(rawbit(upper.broken) == (not (proper(y) and early)), "early exit")

        a, b = rim(lower, lower.left), rim(lower, lower.right)
        i = (word >> 1 & 7) % 6
        require(proper(a) and proper(b) and triangle(b, i) and equal(b, i), "second reply")
        require(a == ([0, 3, 1, 3, 2, 3] if word & 1 else [0, 1, 2, 0, 2, 1]),
                "first reply independent of the second request")
        p = [word >> k & 3 for k in (4, 6, 8)]
        valid = len(set(p)) == 3
        require(rawbit(fronts[1][0]) == valid, "permutation guard")
        if valid:
            p.append(next(k for k in PALETTE if k not in p))
            require(rim(lower, lower.perm) == p, "arbitrary relative permutation")
            require(rawbit(fronts[1][1]) == fit(a, b, p), "obstruction test")
    # Eight triangle answers, six rotated mixed questions with six replies
    # each, two narrow flat replies, four wide ones with six fresh answers.
    require(len(visited) == 8 + 6*6 + 2 + 4*6, "all legal reply histories")


def main(um, bridge, dk, folder, full):
    prove_laws(um, bridge, dk, folder, 4, lambda t: [Strategy(t, full), Obstruction(t)],
               inspect, lambda cases: cases[0].broken)
    measure(um, folder)
    broken_join(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for argument in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(argument, type=lambda s: Path(s).resolve())
    parser.add_argument("--full", action="store_true", help="use all twenty-four permutations")
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output, args.full)
