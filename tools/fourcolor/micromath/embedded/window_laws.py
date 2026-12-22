"""Incidences of the two cycle bits on a remote face in stock Micromath."""

from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law, inspect
from midpoint import prove_laws
from replay import rejected


class Window(Law):
    """If one side of the square is missing, a bit detects the bottom side."""

    def __init__(self, terms, name):
        super().__init__(terms, name)
        x, y, z, w = range(2, 6)  # two successive labels (x,y) and (z,w)
        dx, dy = self.xor(x, z), self.xor(y, w)
        bottom = self.both(dx, self.both(-y, -w))
        if name == 'top':
            missing = self.both(dx, self.both(y, w))
            observed = dx
        elif name == 'left':
            missing = self.both(dy, self.both(-x, -z))
            observed = self.xor(self.both(-x, -y), self.both(-z, -w))
        elif name == 'right':
            missing = self.both(dy, self.both(x, z))
            observed = self.xor(self.both(x, -y), self.both(z, -w))
        else:
            raise ValueError(name)
        self.finish([-self.both(dx, dy), -missing, self.xor(bottom, observed)])

    def inspect(self, val, bits):
        u, v = tuple(bits[:2]), tuple(bits[2:4])
        endpoints = {u, v}
        bottom = endpoints == {(0, 0), (1, 0)}
        side, test = {
            'top': ({(0, 1), (1, 1)}, lambda a: a[0]),
            'left': ({(0, 0), (0, 1)}, lambda a: a == (0, 0)),
            'right': ({(1, 0), (1, 1)}, lambda a: a == (1, 0)),
        }[self.n]
        return [u[0] == v[0] or u[1] == v[1], endpoints != side,
                bottom != (test(u) != test(v))]


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    for argument in ('micromath', 'curriculum', 'dk', 'output'):
        parser.add_argument(argument, type=lambda s: Path(s).resolve())
    args = parser.parse_args()

    def cases(terms):
        return [Window(terms, n) for n in ('top', 'left', 'right')]

    def controls(proofs):
        # Without the exclusion of diagonals 00 to 11 changes the
        # first bit but does not traverse the bottom side.
        p = proofs[0]
        bad = args.output / 'allow-diagonal'
        bad.mkdir()
        t = p.terms
        claim = t.neg(t.conjoin([p.sym(v) for v in p.constraints[1:]]))
        (bad / 'challenge.umd').write_bytes(t.dump(claim))
        rejected(args.micromath, bad, args.output / 'top/proof.ump')
        return p.sym(p.constraints[-1])

    prove_laws(args.micromath, args.curriculum, args.dk, args.output, 4, cases, inspect, controls)
