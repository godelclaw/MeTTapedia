"""Boolean steps of the cap argument, with shared definitions in stock Micromath."""

from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law, inspect
from midpoint import prove_laws
from replay import rejected


class Cap(Law):
    def __init__(self, terms, name):
        super().__init__(terms, name)
        x, y, a, b, c, d, z, w = range(2, 10)
        both, some, xor = self.both, self.any, self.xor
        if name == 'strip':
            # x and y record use by the partner of the preceding rail
            # edges. The next upper edge is a, the lower three are b,c,d.
            # When the middle edge is used, return by both spokes.
            phase = -xor(x, y)
            route = some([-c, both(-a, both(-b, -d))])
            self.finish([phase, xor(x, a), xor(y, b), xor(b, c), xor(c, d),
                         some([xor(a, d), -route])])
        elif name == 'corner':
            # x,y are the wall flags of the two faces on the common edge.
            # a,b are the second labels. The unique sector away from the
            # outside has a nonzero second label. At the other end the
            # order reverses. Each pair of references must still agree.
            self.agreement = [-xor(x, c), -xor(y, d), -xor(a, z), -xor(b, w)]
            start = some([both(x, a), both(y, b)])
            end = some([both(d, w), both(c, z)])
            self.finish([xor(x, y), start, *self.agreement, -end])
        elif name == 'wire':
            # The face value flips at j and remains unchanged across every
            # other port between i and k. x,y and a,b are the readings
            # before and after the two intervening intervals. Equal values
            # at i and k would allow a crossing.
            self.finish([-xor(x, y), xor(y, a), -xor(a, b), -xor(b, x)])
        elif name == 'paste':
            # x,y are patch membership at the two ends of an edge.
            # a,b mark use in the old and new matchings, c is retained use
            # by F. A shared old edge lies inside. A shared new edge must
            # also lie inside. After pasting only the new one can survive.
            inside, outside = both(x, y), both(-x, -y)
            pasted = some([both(inside, b), both(outside, a)])
            self.finish([some([-a, -c, inside]), some([-b, -c, inside]),
                         xor(both(c, pasted), both(c, b))])
        else:
            raise ValueError(name)

    def inspect(self, val, bits):
        x, y, a, b, c, d, z, w = bits[:8]
        if self.n == 'strip':
            path = not c or (a, b, d) == (0, 0, 0)
            return [x == y, x != a, y != b, b != c, c != d, a != d or not path]
        if self.n == 'corner':
            return [x != y, any(i and j for i, j in ((x, a), (y, b))),
                    x == c, y == d, a == z, b == w,
                    all(not (i and j) for i, j in ((d, w), (c, z)))]
        if self.n == 'wire':
            return [x == y, y != a, a == b, b == x]
        chosen = (b if x else a) if x == y else 0
        return [not (a and c) or x*y, not (b and c) or x*y, c*chosen != c*b]


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    for argument in ('micromath', 'curriculum', 'dk', 'output'):
        parser.add_argument(argument, type=lambda s: Path(s).resolve())
    args = parser.parse_args()

    def cases(terms):
        return [Cap(terms, n) for n in ('strip', 'corner', 'wire', 'paste')]

    def controls(proofs):
        # Break agreement on the second label at the first sector. The
        # inputs x=1,y=0,a=1,b=0,c=1,d=0,z=0,w=0 refute the new claim.
        p = proofs[1]
        bad = args.output / 'changed-sector'
        bad.mkdir()
        t = p.terms
        claim = t.neg(t.conjoin([p.sym(v) for i, v in enumerate(p.constraints) if i != 4]))
        (bad / 'challenge.umd').write_bytes(t.dump(claim))
        rejected(args.micromath, bad, args.output / 'corner/proof.ump')
        return p.sym(p.constraints[-1])

    prove_laws(args.micromath, args.curriculum, args.dk, args.output, 4, cases, inspect, controls)
