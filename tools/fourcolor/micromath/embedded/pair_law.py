"""Two openings of one diamond, two one-round obstructions and one joint repair.

The individual tests fix the first terminal and move the second.
Exchanging the roles of old and moved names and inverting the
permutation covers the other direction. The final test uses complete
rows on both folded bands, with the same frame at all sites.
"""

from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path

from cap_moves import contacts
from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from phase_width import columns
from port_laws import measure
from readback import require
from strand_laws import broken_join


P = "0012121203" "021303" "021303"
Q = "0012131203" "031202" "021303"
R = "0112132003" "022013" "022303"
SITES = (*range(10), 11, 12, 13, 14, 15, 21)
FOLDED = tuple((i, j) for i, j, gate in contacts() if gate is None)
# The second row site need not be adjacent to the last site.
WIRE = tuple((SITES.index(i), SITES.index(j)) for i, j in FOLDED
             if i in SITES and j in SITES and {i, j} != {14, 15})


class Trial(Law):
    def equal(self, a, b):
        return -self.any(self.xor(x, y) for x, y in zip(a, b, strict=True))

    def clash(self, row):
        return self.any(self.equal(a, b) for a, b in combinations(row, 2))

    def __init__(self, terms, name, direct):
        super().__init__(terms, name)
        require(len(terms.inputs) == 20, "six colour bits and fourteen choices")
        self.direct = direct
        frame = [(i, i+1) for i in range(2, 10, 2)]
        if name == "joint":
            p, q, r = [[frame[int(c)] for c in word] for word in (P, Q, R)]
            changed = [frame[c] for c in (1, 2, 0, 3)]
            errors = [self.equal(row[i], row[j]) for row in (p, q, r) for i, j in FOLDED]
            for a, b, c in zip(p, q, r, strict=True):
                transported = self.any(self.both(self.equal(b, u), self.equal(c, v))
                                       for u, v in zip(frame, changed, strict=True))
                errors.append(self.both(-self.equal(a, c), -transported))
            contact = self.equal(r[0], r[1])
            errors.extend([-self.equal(p[0], p[1]), -self.equal(q[0], q[1]), contact])
            self.values = p + q + r
            distinct = -self.clash(frame)
            self.finish([distinct, self.any(errors)])
            self.broken = terms.neg(terms.conjoin([self.sym(distinct), self.sym(-contact)]))
            return

        old = [int((P if name == "north" else Q)[i]) for i in SITES]
        perm = frame[:3]
        perm.append(tuple(self.xor(self.xor(a, b), c) for a, b, c in zip(*perm, strict=True)))
        flags = [-1, 1, *range(8, 22)]
        def colour(a):
            return tuple(1 if (a >> i) & 1 else -1 for i in (0, 1))

        def select(bit, a, b):
            return self.any([self.both(-bit, a), self.both(bit, b)])

        guard = [-self.clash(perm[:3]), self.any(perm[0])]
        if direct:
            new = [tuple(select(f, a, b) for a, b in zip(colour(c), perm[c], strict=True))
                   for c, f in zip(old, flags, strict=True)]
            self.values = new
            self.finish(guard + [-self.equal(new[i], new[j]) for i, j in WIRE])
            return
        # A bijection preserves each edge if both ends use it.
        self.values = perm
        def conflict(i, j):
            return self.both(self.both(flags[i], -flags[j]), self.equal(perm[old[i]], colour(old[j])))
        self.finish(guard + [-self.any([conflict(i, j), conflict(j, i)]) for i, j in WIRE])


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases, 20)
    bits = list(columns(20))

    def row(t, n):
        if n == 1:
            return [read(t)]
        a, b = parts(t)
        return row(a, (n+1)//2) + row(b, n//2)

    def shown(case):
        def wire(i):
            return read(case.symbols[abs(i)]) ^ (full if i < 0 else 0)
        return [(wire(a), wire(b)) for a, b in case.values]

    def equal(a, b):
        return full ^ ((a[0] ^ b[0]) | (a[1] ^ b[1]))

    def mask(n, test):
        return sum(1 << w for w in range(1 << n) if test(w)) * (full // ((1 << (1 << n))-1))

    def digits(w):
        return [(w >> (2*i)) & 3 for i in range(4)]

    def permutation(w):
        a, b, c = digits(w)[:3]
        return a, b, c, a ^ b ^ c

    require(len(WIRE) == 38 and len(set(tuple(sorted(e)) for e in WIRE)) == 38,
            "sixteen sites and 38 comparisons")
    require(len(cases) == 3, "three laws")
    perm = [tuple(mask(6, lambda w: permutation(w)[i] >> j & 1) for j in (0, 1))
            for i in range(4)]
    guard = mask(6, lambda w: len(set(permutation(w))) == 4)
    for case, source in zip(cases[:2], (P, Q), strict=True):
        flags = [0, full, *bits[6:]]
        v = []
        for i, bit in zip(SITES, flags, strict=True):
            c = int(source[i])
            v.append(tuple((perm[c][j] & bit) | ((full ^ bit) if c >> j & 1 else 0)
                           for j in (0, 1)))
        require(shown(case) == (v if case.direct else perm), "choice wires")
        valid, move, *tests = row(neg(case.goal), len(WIRE)+2)
        require(valid == guard and move == (perm[0][0] | perm[0][1]), "admission")
        for (i, j), test in zip(WIRE, tests, strict=True):
            require((test & valid) == ((full ^ equal(v[i], v[j])) & valid), "one edge")
        require(read(case.goal) == full, "no proper assignment")
    joint = cases[2]
    frame = list(zip(bits[:8:2], bits[1:8:2], strict=True))
    require(shown(joint) == [frame[int(c)] for c in P + Q + R], "three assignments")
    good, bad = row(neg(joint.goal), 2)
    require(good == mask(8, lambda w: len(set(digits(w))) == 4), "frame")
    for w in range(256):
        names = digits(w)
        p, q, r = [[names[int(c)] for c in s] for s in (P, Q, R)]
        relation = {(names[i], names[j]) for i, j in enumerate((1, 2, 0, 3))}
        error = any(x[i] == x[j] for x in (p, q, r) for i, j in FOLDED)
        error |= any(a != c and (b, c) not in relation for a, b, c in zip(p, q, r, strict=True))
        error |= p[0] != p[1] or q[0] != q[1] or r[0] == r[1]
        require(error == bool(bad >> w & 1), "joint guard")
    require(bad == mask(8, lambda w: bad >> w & 1), "no hidden inputs")
    require(read(joint.goal) == full and read(joint.broken) == (good ^ full), "terminal test")


def main(um, bridge, dk, folder, direct):
    def laws(t):
        return [Trial(t, name, direct) for name in ("north", "shifted", "joint")]

    prove_laws(um, bridge, dk, folder, 5, laws, inspect, lambda cases: cases[-1].broken)
    measure(um, folder)
    broken_join(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for argument in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(argument, type=lambda s: Path(s).resolve())
    parser.add_argument("--direct", action="store_true", help="compare selected colours directly")
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output, args.direct)
