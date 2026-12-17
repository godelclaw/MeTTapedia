"""Checked Boolean steps for the locality and shared matching arguments."""

from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path

from layer_laws import Law, inspect
from midpoint import prove_laws
from replay import rejected


class Repair(Law):
    def __init__(self, terms, name):
        super().__init__(terms, name)
        a, b, c, r, s, t, u, v, w, z = range(2, 12)
        xor, both, any_of = self.xor, self.both, self.any

        def two(row):
            return any_of([both(x, y) for x, y in combinations(row, 2)])

        # The old field requires a on the test edge, and b,c record
        # rivals at its two ends. The new field uses r,s,t.
        old, new = any_of([b, c]), any_of([s, t])
        admissible = [-both(a, old), -both(r, new)]
        clash = any_of([both(a, new), both(r, old)])
        if name == "necessary":
            # u,v are the actual occupancies, possibly optional.
            self.finish([any_of([-a, u]), any_of([-r, v]), -both(u, old),
                         -both(v, new), clash, -xor(u, v)])
        elif name == "padding":
            left = any_of([a, both(r, -old)])
            right = any_of([r, both(a, -new)])
            self.finish([*admissible, xor(xor(left, right), clash)])
        elif name == "unique":
            # Two edges at one vertex. u,v block borrowing at the far ends.
            left = any_of([a, both(r, both(-b, -u))])
            right = any_of([b, both(s, both(-a, -v))])
            self.finish([-both(a, b), -both(r, s), both(left, right)])
        elif name == "cool":
            # Old compulsory edges a,b,c. The reference matching is r,s,t.
            before = [both(x, -y) for x, y in zip((a, b, c), (r, s, t))]
            after = [both(-x, -y) for x, y in zip((a, b, c), (r, s, t))]
            self.finish([two([a, b, c]), -two([r, s, t]),
                         any_of([-any_of(before), two(after)])])
        elif name == "persist":
            # Turning the neighbour on edge a can only remove instability
            # here if this edge was compulsory and one other was too.
            self.finish([two([a, b, c]), -two([-a, b, c]),
                         -both(a, xor(b, c))])
        elif name == "saddle":
            # Across a chordless four-vertex constraint, all opposite
            # pairs would force the four edges of a square.
            pairs = ((a, b, s), (b, c, t), (c, r, u), (r, a, v))
            self.finish([xor(a, b), -xor(a, c), -xor(b, r),
                         *[any_of([-xor(i, j), e]) for i, j, e in pairs],
                         any_of([-s, -t, -u, -v])])
        elif name == "price":
            # Each token has old/new optimum bits a,b and a common bit c
            # in aligned lists of pairs. r,s are compulsory edge bits.
            # Compare the two totals after cancelling common contributions.
            add = [both(s, -r), both(b, -c)]
            remove = [both(r, -s), both(a, -c)]
            def greater(i, j):
                return any_of([both(any_of(i), -any_of(j)), both(two(i), -two(j))])
            self.finish([any_of([-c, a]), any_of([-c, b]),
                         xor(greater(add, remove), greater([b, s], [a, r]))])
        elif name == "seam":
            # Same edge occupancy at the two ports. When unused, require
            # opposite site signs after applying the two shared phases.
            post = xor(xor(c, s), xor(r, t))
            test = xor(xor(c, r), xor(s, t))
            self.finish([-xor(a, b), xor(any_of([a, post]), any_of([b, test]))])
        elif name == "eliminate":
            # Eliminate a common phase z from two unused edges with
            # endpoint signs a,b and c,r. Reconstruct it from the first.
            mid = -xor(a, b)
            self.finish([-xor(xor(a, b), xor(c, r)),
                         any_of([-xor(a, xor(b, mid)), -xor(c, xor(r, mid))])])
        elif name in ("rung", "fill", "excess"):
            # Five two-bit inks, nonzero on the four external legs.
            # The output rails cross, so the first vertex touches x and k.
            x, y, j, k, bridge = (a, b), (c, r), (s, t), (u, v), (w, z)
            def same(i, h):
                return -any_of([xor(i[0], h[0]), xor(i[1], h[1])])
            def add(i, h):
                return xor(i[0], h[0]), xor(i[1], h[1])
            rule = any_of([both(-same(x, y), both(same(j, x), same(k, y))),
                           both(same(x, y), both(same(j, k), -same(x, j)))])
            legs = [any_of(i) for i in (x, y, j, k)]
            if name == "rung":
                self.finish([*legs, any_of(bridge), same(add(x, k), bridge),
                             same(add(y, j), bridge), -rule])
            elif name == "fill":
                ink = add(x, k)
                self.finish([*legs, rule, any_of([-any_of(ink), -same(add(y, j), ink)])])
            else:
                def positive(i, h):
                    return both(same(i, bridge), -same(h, bridge))
                self.finish([*legs, rule, xor(positive(x, y), positive(j, k))])
        elif name == "tick":
            # Two neighbouring faces outside the central pentagon.
            # Each selected face belongs to the first-bit-one island.
            # A selected face with a first-bit-one neighbour forces it in.
            inputs = any_of([xor(a, c), xor(b, r)])
            joined = both(a, c)
            self.finish([inputs, any_of([-s, a]), any_of([-t, c]),
                         -both(joined, xor(s, t)), -xor(a, c),
                         -xor(xor(b, -s), xor(r, -t))])
        else:
            raise ValueError(name)

    def inspect(self, val, bits):
        a, b, c, r, s, t, u, v, w, z = bits
        old, new = b or c, s or t
        clash = (a and new) or (r and old)
        if self.n == "necessary":
            return [a <= u, r <= v, not (u and old), not (v and new), clash, u == v]
        if self.n == "padding":
            return [a+old <= 1, r+new <= 1,
                    ((a or (r and not old)) != (r or (a and not new))) != clash]
        if self.n == "unique":
            return [a+b <= 1, r+s <= 1, (a or (r and not (b or u))) and (b or (s and not (a or v)))]
        if self.n == "cool":
            before = a*(1-r)+b*(1-s)+c*(1-t)
            after = 3-r-s-t-before
            return [a+b+c >= 2, r+s+t <= 1, before == 0 or after >= 2]
        if self.n == "persist":
            return [a+b+c >= 2, 1-a+b+c < 2, not (a and b+c == 1)]
        if self.n == "saddle":
            return [a != b, a == c, b == r, a == b or s, b == c or t,
                    c == r or u, r == a or v, s+t+u+v < 4]
        if self.n == "price":
            return [c <= a, c <= b, (s*(1-r)+b*(1-c) > r*(1-s)+a*(1-c)) != (s+b > r+a)]
        if self.n == "seam":
            return [a == b, (a or (c ^ s) != (r ^ t)) != (b or (c ^ r) != (s ^ t))]
        if self.n in ("rung", "fill", "excess"):
            x, y, j, k, e = (2*i+h for i, h in zip(bits[::2], bits[1::2]))
            legs = [i != 0 for i in (x, y, j, k)]
            rule = (j == k and j != x) if x == y else (j, k) == (x, y)
            if self.n == "rung":
                return [*legs, e != 0, x ^ k == e, y ^ j == e, not rule]
            if self.n == "fill":
                return [*legs, rule, x == k or x ^ k != y ^ j]
            return [*legs, rule, (x == e != y) != (j == e != k)]
        if self.n == "tick":
            return [(a, b) != (c, r), s <= a, t <= c, not (a and c) or s == t,
                    a == c, (b == s) == (r == t)]
        phase = int(a == b)
        return [(a ^ b) == (c ^ r), a == (b ^ phase) or c == (r ^ phase)]


def laws(terms):
    cases = [Repair(terms, n) for n in
             ("necessary", "padding", "unique", "cool", "persist", "saddle", "price", "seam", "eliminate",
              "rung", "fill", "excess", "tick")]
    cases[0].weakened = terms.neg(terms.conjoin([cases[0].sym(x) for x in cases[0].constraints[1:]]))
    return cases


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()

    def controls(cases):
        bad = args.output / "missing-premise"
        bad.mkdir()
        (bad / "challenge.umd").write_bytes(cases[0].terms.dump(cases[0].weakened))
        rejected(args.micromath, bad, args.output / "necessary/proof.ump")
        return cases[-1].sym(cases[-1].constraints[0])

    prove_laws(args.micromath, args.curriculum, args.dk, args.output, 4, laws, inspect, controls)
