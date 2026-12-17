"""Linked Boolean laws for matching exchanges and the three-wire strip."""

from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law, inspect
from midpoint import prove_laws
from replay import rejected


class Exchange(Law):
    """The hypotheses and the negation of the conclusion form the circuit."""

    def one(self, a, b, c):
        return self.both(self.any([a, b, c]),
                         -self.any([self.both(a, b), self.both(a, c), self.both(b, c)]))

    def __init__(self, terms, name):
        super().__init__(terms, name)
        a, b, r, s, h, u, v, x, y, z = range(2, 12)
        xor, both, one = self.xor, self.both, self.one
        if name == "common":
            # A retained edge of opposite signs stays so iff its phases agree.
            self.finish([xor(a, b), -xor(xor(xor(a, r), xor(b, s)), xor(r, s))])
        elif name == "release":
            # A released pair requires phase difference 1 XOR a XOR b.
            self.finish([-xor(h, xor(a, b)), xor(xor(xor(a, r), xor(b, s)), xor(xor(r, s), h))])
        elif name == "shared":
            # Compose two constraints on a shared phase b.
            self.finish([-xor(xor(a, b), s), -xor(xor(b, r), h), xor(xor(a, r), xor(s, h))])
        elif name == "gain":
            # a marks a matched vertex. x marks activity at its old mate.
            # b,r,s specify the incoming edges. The operated set is closed.
            active = self.any([b, r, s])
            keep = both(a, both(-active, -x))
            self.finish([self.any([-active, one(b, r, s)]), self.any([-a, -xor(active, x)]),
                         xor(-self.any([keep, active]), both(-a, -active))])
        elif name == "relay":
            # Parent labels a,r and child labels b,s. Carry the phase h.
            child = -xor(h, xor(a, b))
            self.finish([-xor(xor(a, b), xor(r, s)),
                         self.any([-xor(xor(a, h), xor(b, child)),
                                   -xor(xor(r, h), xor(s, child))])])
        elif name == "fence":
            # Crossing wires a,b,r,s,h,u in cyclic order. v and x are
            # internal pairs pinning the top ends of b and of r,s.
            even = -xor(xor(xor(a, b), xor(r, s)), xor(h, u))
            self.finish([even, a, h, u, v, x, -both(v, b), -both(x, r), -both(x, s)])
        elif name == "row":
            # a,b occupancy of incoming edges; r,s their signs when unused.
            # h is the horizontal edge, u,v go down, x,y are vertex signs.
            fits = both(-both(a, b), self.any([a, b, -xor(r, s)]))
            legal = [one(a, h, u), one(b, h, v), self.any([a, -xor(r, x)]),
                     self.any([b, -xor(s, y)]), self.any([h, xor(x, y)])]
            wrong = self.any([xor(h, both(-a, -b)), xor(u, b), xor(v, a),
                              both(-u, xor(x, xor(s, a))), both(-v, xor(y, xor(r, b)))])
            self.finish([fits, *legal, wrong])
        elif name == "double":
            # Read the outputs of the first row at the opposite ends.
            # Reapplying the forced row must return the original tokens.
            fits = both(-both(a, b), self.any([a, b, -xor(r, s)]))
            p, q = -xor(s, a), -xor(r, b)
            self.finish([fits, self.any([both(both(-a, -b), xor(p, q)),
                                        both(-a, xor(-xor(q, b), r)),
                                        both(-b, xor(-xor(p, a), s))])])
        elif name == "cap":
            # a,b,r are the three wire occupancies; s,h,u the triangle edges.
            # v,x,y are the three signs.
            self.finish([one(a, s, u), one(b, h, s), one(r, u, h), self.any([s, xor(v, x)]),
                         self.any([h, xor(x, y)]), self.any([u, xor(y, v)]),
                         self.any([-one(a, b, r), both(a, xor(x, y)),
                                   both(b, xor(v, y)), both(r, xor(v, x))])])
        elif name == "block":
            self.finish([one(a, b, r), -one(both(-a, -b), both(-a, -r), both(-b, -r))])
        else:
            raise ValueError(name)

    def inspect(self, val, bits):
        a, b, r, s, h, u, v, x, y, z = bits
        if self.n == "common":
            return [a != b, ((a ^ r) != (b ^ s)) != (r == s)]
        if self.n == "release":
            return [h == (a ^ b), ((a ^ r) != (b ^ s)) != ((r ^ s) == (1 ^ h))]
        if self.n == "shared":
            return [(a ^ b) == s, (b ^ r) == h, (a ^ r) != (s ^ h)]
        if self.n == "gain":
            active = b+r+s > 0
            survives = a and not active and not x
            return [b+r+s <= 1, not a or active == x,
                    (not (survives or active)) != (not a and not active)]
        if self.n == "relay":
            child = 1 ^ a ^ b ^ h
            return [(a ^ b) == (r ^ s), (a ^ h) == (b ^ child) or (r ^ h) == (s ^ child)]
        if self.n == "fence":
            return [(a+b+r+s+h+u) % 2 == 0, a, h, u, v, x, v+b <= 1, x+r <= 1, x+s <= 1]
        if self.n == "row":
            actual = h, None if u else x, None if v else y
            forced = int(a+b == 0), None if b else s ^ a, None if a else r ^ b
            return [a+b == 1 or (a+b == 0 and r == s), a+h+u == 1, b+h+v == 1,
                    a or x == r, b or y == s, h or x != y, actual != forced]
        if self.n == "double":
            def turn(i, j):
                if i is None:
                    return 1-j, None
                if j is None:
                    return None, 1-i
                return i, j

            def across(i):
                return None if i is None else 1-i

            start = None if a else r, None if b else s
            if a+b == 2:
                return [False, False]
            mid = tuple(map(across, turn(*start)))
            end = tuple(map(across, turn(*mid)))
            return [a+b == 1 or r == s, (a+b == 0 and mid[0] != mid[1]) or end != start]
        if self.n == "cap":
            signs = {i for occ, i in zip((a, b, r), (v, x, y)) if not occ}
            return [a+s+u == 1, b+h+s == 1, r+u+h == 1, s or v != x,
                    h or x != y, u or y != v, a+b+r != 1 or len(signs) != 1]
        return [a+b+r == 1, sum(i+j == 0 for i, j in ((a, b), (a, r), (b, r))) != 1]


def laws(terms):
    cases = [Exchange(terms, s) for s in
             ("common", "release", "shared", "gain", "relay", "fence", "row", "double", "cap", "block")]
    cases[0].weakened = terms.neg(cases[0].sym(cases[0].constraints[-1]))
    return cases


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()

    def controls(cases):
        # Dropping the initial sign condition fails when all four bits are zero.
        directory = args.output / "missing-premise"
        directory.mkdir()
        (directory / "challenge.umd").write_bytes(cases[0].terms.dump(cases[0].weakened))
        rejected(args.micromath, directory, args.output / "common/proof.ump")
        return cases[0].sym(cases[0].constraints[0])

    prove_laws(args.micromath, args.curriculum, args.dk, args.output, 4, laws, inspect, controls)
