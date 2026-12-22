"""One-pair repair. Check the vertex law, cut composition and bridge criterion."""

from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law, inspect
from midpoint import prove_laws
from replay import rejected


class Pair(Law):
    def __init__(self, terms, name):
        super().__init__(terms, name)
        xor, both = self.xor, self.both
        x, y, u, v, a, b, c, d = range(2, 10)
        if name == 'vertex':
            # x,y are the old incidences outside B. The B edge is shared
            # when u is set. a,b toggle the incidences. Match exactly once.
            exposed = -self.any([x, y, u])
            demand = xor(exposed, u)
            final = xor(xor(x, a), xor(y, b))
            self.finish([-both(x, y), -both(u, self.any([x, y])),
                         xor(final, -xor(xor(a, b), demand))])
        elif name == 'compose':
            # On one closed side, x,y,u are membership bits. Two pieces
            # contribute release parities a,b. The middle port cancels.
            self.finish([-xor(xor(x, y), a), -xor(xor(y, u), b),
                         xor(xor(x, u), xor(a, b))])
        elif name == 'bridge':
            # Two bits suffice to label the components of four endpoints.
            # Unused components have zero demand.
            points = ((x, a), (y, b), (u, c), (v, d))

            def same(i, j):
                return both(*[-xor(r, s) for r, s in zip(points[i], points[j])])

            def odd(i):
                return xor(xor(same(i, 0), same(i, 1)), xor(same(i, 2), same(i, 3)))

            paired = self.any([both(same(0, 2), same(1, 3)), both(same(0, 3), same(1, 2))])
            self.finish([-same(0, 1), xor(paired, -self.any(odd(i) for i in range(4)))])
        else:
            raise ValueError(name)

    def inspect(self, val, bits):
        x, y, u, v, a, b, c, d = bits[:8]
        if self.n == 'vertex':
            demand = (x+y+u == 0) ^ u
            return [x+y <= 1, not (u and (x or y)),
                    ((x ^ a) + (y ^ b) == 1) != (a ^ b == demand)]
        if self.n == 'compose':
            return [x ^ y == a, y ^ u == b, x ^ u != a ^ b]
        points = [x+2*a, y+2*b, u+2*c, v+2*d]
        even = all(points.count(i) % 2 == 0 for i in range(4))
        paired = sorted(points[:2]) == sorted(points[2:])
        return [points[0] != points[1], paired != even]


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    for argument in ('micromath', 'curriculum', 'dk', 'output'):
        parser.add_argument(argument, type=lambda s: Path(s).resolve())
    args = parser.parse_args()

    def cases(terms):
        return [Pair(terms, n) for n in ('vertex', 'compose', 'bridge')]

    def controls(proofs):
        # If both old ends already meet, the new ends may meet elsewhere.
        # Labels 0,0,1,1 falsify the statement without separation.
        p = proofs[-1]
        bad = args.output / 'unseparated'
        bad.mkdir()
        (bad / 'challenge.umd').write_bytes(p.terms.dump(p.terms.neg(p.sym(p.constraints[1]))))
        rejected(args.micromath, bad, args.output / 'bridge/proof.ump')
        return p.sym(p.constraints[0])

    prove_laws(args.micromath, args.curriculum, args.dk, args.output, 4, cases, inspect, controls)
