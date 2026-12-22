"""Finite local checks for the folded ladders and the common exterior law.

The Lean proofs supply the embedding, disjointness and arbitrary lengths.
Here the two cap shapes share an odd-cycle test. The matching change at
the fold uses a single alternating phase along eight sites.
"""

from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law, inspect
from midpoint import prove_laws
from replay import rejected


class Fold(Law):
    def __init__(self, terms, name):
        super().__init__(terms, name)
        row = list(range(2, 10))
        xor, both, some = self.xor, self.both, self.any
        path = [xor(x, y) for x, y in zip(row, row[1:])]
        if name == 'odd':
            # 0..5 is a five-edge path. Close by identifying its ends
            # or by passing through one more vertex, numbered 6.
            x, y, z, detour = row[0], row[5], row[6], row[7]
            self.finish([*path[:5], some([detour, -xor(x, y)]),
                         some([-detour, xor(x, z)]), some([-detour, xor(y, z)])])
        elif name == 'fold':
            # Vertical edges have even indices, rungs odd ones.
            # The two complementary matchings must each contain every
            # equal-sign edge. One phase bit then determines the path.
            missing_old = some(-e for e in path[::2])
            missing_new = some(-e for e in path[1::2])
            wrong = some(xor(row[0] if i % 2 == 0 else -row[0], x)
                         for i, x in enumerate(row[1:], 1))
            # A proposed verdict must agree in both descriptions.
            verdict = 10
            self.finish([-xor(some([missing_old, missing_new]), verdict),
                         xor(wrong, verdict)])
        elif name == 'reserve':
            # One vertex on a cut. u,v indicate occupation by the
            # original and replacement common exterior. l,r are the
            # two interior requests. A previously free port stays free.
            u, v, l, r, port = row[:5]
            self.finish([-both(u, l), -both(u, r), some([-l, port]),
                         some([-r, port]), some([-port, u, -v]),
                         some([both(v, l), both(v, r)])])
        else:
            raise ValueError(name)

    def inspect(self, val, bits):
        if self.n == 'odd':
            return [*(bits[i] != bits[i+1] for i in range(5)),
                    bits[7] or bits[0] == bits[5],
                    not bits[7] or bits[0] != bits[6],
                    not bits[7] or bits[5] != bits[6]]
        if self.n == 'fold':
            old = {1, 3, 5}
            new = {0, 2, 4, 6}
            required = {i for i in range(7) if bits[i] == bits[i+1]}
            alternating = all(bits[i] == (bits[0] ^ (i % 2)) for i in range(8))
            clash = not (required <= old and required <= new)
            return [clash == bits[8], (not alternating) != bits[8]]
        u, v, l, r, port = bits[:5]
        return [u+l <= 1, u+r <= 1, l <= port, r <= port, not port or u or not v,
                max(v+l, v+r) > 1]


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    for argument in ('micromath', 'curriculum', 'dk', 'output'):
        parser.add_argument(argument, type=lambda s: Path(s).resolve())
    args = parser.parse_args()

    def cases(terms):
        return [Fold(terms, n) for n in ('odd', 'fold', 'reserve')]

    def controls(proofs):
        # Dropping the reservation permits u=0,v=1,l=1,r=0 at a port.
        p = proofs[-1]
        bad = args.output / 'unreserved'
        bad.mkdir()
        cs = p.constraints[:4] + p.constraints[5:]
        weak = p.terms.neg(p.terms.conjoin([p.sym(i) for i in cs]))
        (bad / 'challenge.umd').write_bytes(p.terms.dump(weak))
        rejected(args.micromath, bad, args.output / 'reserve/proof.ump')
        return p.sym(p.constraints[0])

    prove_laws(args.micromath, args.curriculum, args.dk, args.output, 4, cases, inspect, controls)
