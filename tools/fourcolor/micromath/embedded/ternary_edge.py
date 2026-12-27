"""Track an edge difference under a pair exchange on a boundary arc."""

from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


class Edge(Law):
    def __init__(self, terms, axis):
        super().__init__(terms, str(axis))
        self.axis = axis
        x, y = (2, 3), (4, 5)
        l, r, upper = 6, 7, 8

        def side(t):
            return {1: t[1], 2: t[0], 3: self.xor(*t)}[axis]

        def add(t, u):
            return tuple(self.xor(a, b) for a, b in zip(t, u))

        def shift(t, flag):
            return tuple(self.xor(a, flag) if axis >> j & 1 else a for j, a in enumerate(t))

        left = -self.xor(side(x), upper)
        right = -self.xor(side(y), upper)
        u = shift(x, self.both(l, left))
        v = shift(y, self.both(r, right))
        cut = self.xor(l, r)
        turn = self.xor(side(x), side(y))
        legal = self.both(self.any(add(x, y)), self.any([-cut, turn]))

        # If both endpoints lie on the arc, an axial difference stays fixed.
        change = self.any([self.both(l, r), self.both(cut, self.any([
            self.both(l, left), self.both(r, right)]))])
        expected = shift(add(x, y), self.both(change, turn))
        actual = add(u, v)
        bad = self.any([*add(expected, actual), -self.any(actual),
                        self.xor(side(x), side(u)), self.xor(side(y), side(v))])
        self.finish([legal, bad])
        if axis == 1:
            # Drop the endpoint test. Some edges no longer have the claimed digit.
            wrong = shift(add(x, y), self.both(self.any([l, r]), turn))
            self.control = terms.neg(self.sym(self.both(legal, self.any(add(wrong, actual)))))


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    for law in cases:
        good, bad = map(read, parts(neg(law.goal)))
        axis = law.axis
        rest = [t for t in (1, 2, 3) if t != axis]
        for bits in range(1024):
            x, y = bits & 3, bits >> 2 & 3
            l, r = bits >> 4 & 1, bits >> 5 & 1
            pair = rest if bits & 64 else (0, axis)
            turn = (x in pair) != (y in pair)
            legal = x != y and (l == r or turn)

            def swap(t, z):
                return z[1-z.index(t)] if t in z else t

            u, v = swap(x, pair) if l else x, swap(y, pair) if r else y
            change = l if l == r else (x if l else y) in pair
            digit = swap(x ^ y, rest) if change else x ^ y
            fail = u == v or u ^ v != digit or (x in pair) != (u in pair) or (y in pair) != (v in pair)
            require((good >> bits) & 1 == legal, "edge hypotheses")
            require((bad >> bits) & 1 == fail, "digit and endpoints")
        require(read(law.goal) == full, "edge exchange")
    require(read(cases[0].control) != full, "missing endpoint test")


def main(um, bridge, dk, folder):
    def cases(terms):
        return [Edge(terms, a) for a in range(1, 4)]

    prove_laws(um, bridge, dk, folder, 4, cases, inspect, lambda laws: laws[0].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
