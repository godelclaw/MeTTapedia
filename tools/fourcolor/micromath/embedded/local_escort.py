"""Finite laws for strict matching moves, parity routing and reflected caps.

Run the linked stock proof on ten independent input bits. Readback tests
the truth table of every premise and conclusion before generating proofs.
"""

from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law, inspect
from midpoint import prove_laws
from replay import rejected


class Corner(Law):
    def enough(self, row, n):
        q = [1] + [-1]*n
        for bit in row:
            for i in range(n, 0, -1):
                q[i] = self.any((q[i], self.both(bit, q[i-1])))
        return q[n]

    def __init__(self, terms, name):
        super().__init__(terms, name)
        a, b, c, d, x, y, z, t, u, v = range(2, 12)
        xor, both, some = self.xor, self.both, self.any
        if name == 'receive':
            # 00 vacant, 01 relaying, 10 single, 11 double.
            rows = [(a, b), (c, d), (x, y)]
            double = [both(i, j) for i, j in rows]
            relay = [both(-i, j) for i, j in rows]
            occupied = [i for i, _ in rows]
            load = [some(e) for e in rows] + double
            self.finish([-both(some(double), self.enough(occupied, 3)),
                         -both(some(relay), self.enough(occupied, 2)),
                         -both(some(double), self.enough(relay, 2)),
                         some((self.enough(load, 5),
                               both(self.enough(load, 4), -self.enough(double, 2))))])
        elif name == 'interval':
            # a,b are the old signs and c,d are the target signs.
            # x,y say which endpoints are inside the reversed interval.
            old = -xor(a, b)
            self.finish([xor(c, d), some((old, -xor(x, y))),
                         -both(both(x, y), xor(xor(a, c), xor(b, d))),
                         xor(-xor(xor(a, x), xor(b, y)), both(old, -some((x, y))))])
        elif name == 'cool':
            # First row compulsory at a hot site. The second row can
            # be any matching at all, including either comparison.
            old = [both(i, -j) for i, j in zip((a, b, c), (x, y, z))]
            new = [both(-i, -j) for i, j in zip((a, b, c), (x, y, z))]
            self.finish([self.enough((a, b, c), 2), -self.enough((x, y, z), 2),
                         some(both(self.enough(new, i), -self.enough(old, i))
                              for i in range(1, 4))])
        elif name == 'parity':
            # Two route contributions can share an edge and cancel.
            p, q = xor(a, xor(c, x)), xor(b, xor(d, y))
            self.finish([-both(a, b), -xor(xor(xor(c, d), xor(x, y)), -xor(a, b)),
                         -xor(p, q)])
        elif name == 'reflection':
            # A marked site (high bit 1), two adjacent spine vertices,
            # and three consecutive opposite sites with middle bit high=0.
            def different(i, j):
                return some(xor(r, s) for r, s in zip(i, j))

            apex, l, r = (1, a), (b, c), (d, x)
            west, mid, east = (y, z), (-1, t), (u, v)
            self.finish([different(apex, l), different(apex, r), different(l, r),
                         different(l, west), different(l, mid), different(r, mid),
                         different(r, east), different(west, mid), different(mid, east),
                         -some((y, u))])
        else:
            raise ValueError(name)

    def inspect(self, val, bits):
        a, b, c, d, x, y, z, t, u, v = bits
        if self.n == 'receive':
            codes = (2*a+b, 2*c+d, 2*x+y)
            arms = codes.count(3)
            send = codes.count(1)
            busy = sum(j >= 2 for j in codes)
            return [not arms or busy < 3, not send or busy <= 1, not arms or send <= 1,
                    busy+send+arms > 3+(arms >= 2)]
        if self.n == 'interval':
            return [c != d, a == b or x == y, not (x and y) or (a == c) == (b == d),
                    ((x ^ a) == (y ^ b)) != (a == b and not x and not y)]
        if self.n == 'cool':
            before = (a, b, c)
            missing = [i for i, j in zip(before, (x, y, z)) if not j]
            return [sum(before) >= 2, x+y+z <= 1, missing.count(0) > missing.count(1)]
        if self.n == 'parity':
            return [a+b <= 1, (a+b+c+d+x+y) % 2 == 1, (a ^ c ^ x)+(b ^ d ^ y) != 1]
        apex, l, r, w, e = 2+a, 2*b+c, 2*d+x, 2*y+z, 2*u+v
        return [apex != l, apex != r, l != r, l != w, l != t, r != t, r != e,
                w != t, t != e, w < 2 and e < 2]


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    for argument in ('micromath', 'curriculum', 'dk', 'output'):
        parser.add_argument(argument, type=lambda s: Path(s).resolve())
    args = parser.parse_args()

    def cases(terms):
        return [Corner(terms, n) for n in ('receive', 'interval', 'cool', 'parity', 'reflection')]

    def controls(proofs):
        # Without adjacency of the two spine sites both could take
        # the same spare colour.
        p = proofs[-1]
        bad = args.output / 'unrelated'
        bad.mkdir()
        cs = p.constraints[:2] + p.constraints[3:]
        weak = p.terms.neg(p.terms.conjoin([p.sym(i) for i in cs]))
        (bad / 'challenge.umd').write_bytes(p.terms.dump(weak))
        rejected(args.micromath, bad, args.output / 'reflection/proof.ump')
        return p.sym(p.constraints[0])

    prove_laws(args.micromath, args.curriculum, args.dk, args.output, 4, cases, inspect, controls)
