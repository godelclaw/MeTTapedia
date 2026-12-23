"""The local cubic rule for two disjoint changes of matching."""

from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law, inspect
from midpoint import prove_laws
from replay import rejected


class Square(Law):
    """F,H form the old pair. J replaces F and K replaces H."""

    def __init__(self, terms, name):
        super().__init__(terms, name)
        f, h, j, k = slots = [(a, a + 1) for a in range(2, 10, 2)]
        marked = 10

        def same(a, b):
            return -self.any(self.xor(x, y) for x, y in zip(a, b))

        def pair(a, b):
            return -self.xor(marked, same(a, b))

        # At a marked endpoint all mates coincide. Else a pair must
        # use distinct edges. Code 11 is the excluded fourth direction.
        valid = [-self.both(*u) for u in slots]
        initial = [pair(f, h), pair(j, h), pair(f, k)]
        together = pair(j, k)
        disjoint = self.any([same(f, j), same(h, k)])
        bad = [together, -disjoint] if name == 'necessary' else [disjoint, -together]
        self.finish(valid + initial + bad)

    def inspect(self, val, bits):
        f, h, j, k = slots = [bits[i:i + 2] for i in range(0, 8, 2)]
        marked = bits[8]

        def pair(a, b):
            return (a == b) == marked

        both = pair(j, k)
        apart = f == j or h == k
        bad = [both, not apart] if self.n == 'necessary' else [apart, not both]
        return [*(s != (1, 1) for s in slots), pair(f, h), pair(j, h), pair(f, k), *bad]


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    for argument in ('micromath', 'curriculum', 'dk', 'output'):
        parser.add_argument(argument, type=lambda s: Path(s).resolve())
    args = parser.parse_args()

    def cases(terms):
        return [Square(terms, n) for n in ('necessary', 'sufficient')]

    def controls(proofs):
        # Without the degree restriction both replacements can change
        # at a vertex and still occupy distinct edges (four directions).
        p = proofs[0]
        bad = args.output / 'four-directions'
        bad.mkdir()
        t = p.terms
        claim = t.neg(t.conjoin([p.sym(v) for v in p.constraints[4:]]))
        (bad / 'challenge.umd').write_bytes(t.dump(claim))
        rejected(args.micromath, bad, args.output / 'necessary/proof.ump')
        return p.sym(p.constraints[-1])

    prove_laws(args.micromath, args.curriculum, args.dk, args.output, 4, cases, inspect, controls)
