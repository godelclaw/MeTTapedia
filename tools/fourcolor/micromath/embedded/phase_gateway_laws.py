"""Paths in a vertex link, a second exit and seven cyclic pentagon patterns."""

from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


NAMES = ("cut", "present", "threshold", "patterns")
RIMS = ("56665", "56556", "55556", "55555", "55566", "56666", "56566")


class Gateway(Law):
    def __init__(self, terms, name):
        super().__init__(terms, name)
        require(len(terms.inputs) == 10, "ten inputs")
        a, b, c, d, x, y, z, t, u, v = range(2, 12)
        xor = self.xor

        def all_of(*bits):
            return -self.any([-k for k in bits])

        def valid(f, l, change):
            return self.any([-xor(f, l), change])

        def present(f, l, change):
            # First, last, at least one transition.
            return self.any([f, change]), self.any([-f, change])

        def join(first, second):
            f, l, change = first
            p, q, other = second
            return f, q, self.any([change, other, xor(l, p)])

        def plus(first, second):
            # At least one deletion, at least two deletions.
            p, q = first
            r, s = second
            return self.any([p, r]), self.any([q, s, self.both(p, r)])

        if name == "cut":
            # Put the proposed deleted exit first, leaving a nonempty path.
            dead, live = present(a, b, c)
            two = plus((x, -1), (dead, d))[1]
            first = all_of(x, valid(a, b, c), self.any([-d, dead]), live)
            given = self.both(first, two)
            bad = -c
            self.broken = terms.neg(terms.conjoin([self.sym(first), self.sym(bad)]))
        elif name == "present":
            left, right = (a, b, c), (x, y, z)
            given = self.both(valid(*left), valid(*right))
            out = join(left, right)
            expected = [self.any(pair) for pair in zip(present(*left), present(*right))]
            bad = self.any([-valid(*out)] +
                           [xor(l, r) for l, r in zip(present(*out), expected)])
        elif name == "threshold":
            rows = ((a, b), (x, y), (u, v))
            given = all_of(*(self.any([-l, f]) for f, l in rows))
            left = plus(plus(*rows[:2]), rows[2])
            right = plus(rows[0], plus(*rows[1:]))
            two = self.any([b, y, v] + [self.both(i, j)
                            for i, j in combinations((a, x, u), 2)])
            bad = self.any([xor(left[0], right[0]), xor(left[1], right[1]),
                            xor(left[1], two), xor(left[0], self.any([a, x, u]))])
        else:
            ring = (a, b, c, d, x)
            given = self.any(ring)
            matches = []
            for rim in RIMS:
                for start in range(5):
                    matches.append(all_of(*(ring[(start-i) % 5] * (1 if f == "5" else -1)
                                            for i, f in enumerate(rim))))
            bad = -self.any(matches)
        self.fields = list(map(self.sym, (given, bad)))
        self.finish([given, bad])


def readback(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    require(tuple(s.n for s in cases) == NAMES, "law order")
    for case in cases:
        require(parts(neg(case.goal)) == tuple(case.fields), "statement shape")
        fields = list(map(read, case.fields))
        broken = count = 0
        for word in range(1024):
            bits = [(word >> i) & 1 for i in range(10)]
            a, b, c, d, x, y, z, t, u, v = bits
            if case.n == "cut":
                path = {a, b} if not c else {0, 1}
                first = x == 1 and (c or a == b) and (not d or 1 in path) and 0 in path
                given = first and 1 in path
                bad = not c
                if first and bad:
                    broken |= 1 << word
            elif case.n == "present":
                given = (c or a == b) and (z or x == y)
                one = {a} if not c else {0, 1}
                other = {x} if not z else {0, 1}
                mixed = c or z or b != x
                result = {0, 1} if mixed else {a}
                bad = (not mixed and a != y) or result != one.union(other)
            elif case.n == "threshold":
                rows = ((a, b), (x, y), (u, v))
                given = all(f >= l for f, l in rows)
                def add(i, j):
                    return max(i[0], j[0]), int(i[1] or j[1] or i[0] + j[0] == 2)
                total = max(a, x, u), int(max(b, y, v) or a + x + u >= 2)
                bad = (add(add(rows[0], rows[1]), rows[2]) != total or
                       add(rows[0], add(rows[1], rows[2])) != total)
            else:
                rim = "".join("5" if f else "6" for f in bits[:5])
                given = "5" in rim
                bad = not any(r in rim + rim for r in RIMS)
            count += given
            require(tuple((r >> word) & 1 for r in fields) == (given, bad), case.n)
        require(count > 0 and read(case.goal) == full, "nonvacuous implication")
        if case.n == "cut":
            require(read(case.broken) ^ full == broken != 0, "missing second deletion")
            print("failures without the second deletion", broken.bit_count())


def main(um, bridge, dk, folder):
    prove_laws(um, bridge, dk, folder, 4,
               lambda t: [Gateway(t, name) for name in NAMES],
               readback, lambda cs: cs[0].broken)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
