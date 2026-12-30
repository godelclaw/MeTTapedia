"""Checked Boolean laws for the two parities of a five-port turn."""

from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from strand_laws import broken_join


class Edge(Law):
    """The ranks A,C,B,D are 00,01,10,11. Select whole components."""

    def __init__(self, terms):
        super().__init__(terms, "inversions")
        a, b, c, d, x, y = range(2, 8)
        both, xor = self.both, self.xor

        def down(a, b, c, d):
            return self.any((both(a, -c), both(-xor(a, c), both(b, -d))))

        def roll(a, b):
            return -xor(a, b), -b

        proper = self.any((xor(a, c), xor(b, d)))
        legal = self.any((xor(a, c), -xor(x, y)))
        before = down(a, b, c, d)
        after = down(a, xor(b, x), c, xor(d, y))
        changed = xor(before, after)
        internal = both(-xor(a, c), both(x, y))
        shifted = xor(before, down(*roll(a, b), *roll(c, d)))
        lowest = self.any((both(-a, -b), both(-c, -d)))
        self.wires = list(map(self.sym, (proper, legal, before, after, changed, internal,
                                         shifted, lowest)))
        bad = self.any((xor(changed, internal), xor(shifted, lowest)))
        self.finish([proper, legal, bad])
        self.broken = terms.neg(terms.conjoin(list(map(self.sym, (proper, bad)))))


class Carry(Law):
    """The input constraints are the totals of the vertex and edge identities."""

    def __init__(self, terms):
        super().__init__(terms, "carry")
        s, t, w, a, b, c, k, h = range(2, 10)
        xor = self.xor
        self.finish([xor(s, t), xor(t, w), -xor(xor(a, b), xor(k, h)), xor(k, h),
                     -xor(xor(b, c), -w), self.any((-xor(t, s), xor(c, xor(s, a))))])


class Clock(Law):
    """Track the sign, the inversion bit and the distinguished port through twenty turns."""

    def __init__(self, terms):
        super().__init__(terms, "period")
        s, a = 2, 3
        ring = list(range(4, 9))
        initial = [s, a, *ring]
        valid = self.both(self.any(ring), -self.any(self.both(x, y)
                                                   for x, y in combinations(ring, 2)))
        failed = []
        self.readings = [self.sym(valid)]
        for n in range(1, 21):
            s, a = -s, self.xor(a, s)
            ring = ring[-3:]+ring[:-3]
            current = [s, a, *ring]
            different = self.any(self.xor(x, y) for x, y in zip(initial, current, strict=True))
            failed.append(different if n == 20 else -different)
            self.readings.extend(map(self.sym, current))
        self.finish([valid, self.any(failed)])


def values(m):
    def bit(i):
        return (m >> i) & 1

    u, v = 2*bit(0)+bit(1), 2*bit(2)+bit(3)
    x, y = bit(4), bit(5)
    before, after = u > v, (u ^ x) > (v ^ y)
    same = u//2 == v//2
    edge = [u != v, not same or x == y, before, after, before != after, same and x and y,
            before != ((u-1) % 4 > (v-1) % 4), min(u, v) == 0]
    s, t, w, a, b, c, k, h = map(bit, range(8))
    carry = [s != t, t != w, (a+b+k+h) % 2 == 0, k != h, (b+c+w) % 2 == 1,
             t+2*c != (1+s+2*a) % 4]
    ring = (m >> 2) & 31
    readings = [ring.bit_count() == 1]
    for n in range(1, 21):
        pos = (m+n) % 4
        readings.extend([pos % 2, pos // 2, *(bit(2+(i-3*n) % 5) for i in range(5))])
    return edge+carry+readings


def readback(raw, cases):
    read, neg, _, full = decode(raw, cases)
    edge, carry, clock = cases
    wires = [*edge.wires, *map(carry.sym, carry.constraints), *clock.readings]
    for t, column in zip(wires, zip(*(values(m) for m in range(1024))), strict=True):
        require(read(t) == sum(1 << m for m, v in enumerate(column) if v), "input semantics")
    for case in cases:
        inputs = [case.sym(x) for x in case.constraints]
        require(case.terms.conjoin(inputs) == neg(case.goal), "serialized constraints")
        require(read(case.goal) == full, "law")
    require(read(edge.broken) != full, "partial component should fail")


def main(um, bridge, dk, folder):
    prove_laws(um, bridge, dk, folder, 4,
               lambda t: [Edge(t), Carry(t), Clock(t)], readback, lambda c: c[0].broken)
    measure(um, folder)
    broken_join(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for argument in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(argument, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
