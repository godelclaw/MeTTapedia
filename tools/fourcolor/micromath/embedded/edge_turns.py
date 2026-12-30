"""Six effects of an open fan and the five-vertex boundary test."""

from argparse import ArgumentParser
from pathlib import Path

from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from strand_laws import broken_join


class Fan(Law):
    """Sign bit and indicators of positions 1 and 2 modulo three."""

    def coordinate(self, k):
        a, b = k+1, k+2
        return k, self.both(a, -b), self.both(b, -a)

    def choose(self, s, a, b):
        return self.any([self.both(s, a), self.both(-s, b)])

    def link(self, x, y):
        p, a, b = x
        q, c, d = y
        u = [-self.any([a, b]), a, b]
        v = [-self.any([c, d]), self.choose(p, d, c), self.choose(p, c, d)]

        def entry(n):
            return self.any(self.both(u[i], v[(n-i) % 3]) for i in range(3))

        return self.xor(p, q), entry(1), entry(2)

    def reverse(self, x):
        s, a, b = x
        return s, a, self.choose(s, -self.any([a, b]), b)

    def different(self, x, y):
        return self.any(self.xor(a, b) for a, b in zip(x, y, strict=True))


class Group(Fan):
    def __init__(self, terms, name):
        super().__init__(terms, name)
        x, y = self.coordinate(2), self.coordinate(5)
        k = 3 if name == "compose" else 2
        proper = -self.any(self.both(3+3*i, 4+3*i) for i in range(k))
        if name == "compose":
            z = self.coordinate(8)
            u, v = self.link(x, y), self.link(y, z)
            a, b = self.link(u, z), self.link(x, v)
            self.wires = [*x, *y, *z, *u, *v, *a, *b]
            self.finish([proper, self.different(a, b)])
        elif name == "reverse":
            u, v = self.reverse(x), self.reverse(y)
            a, b = self.reverse(self.link(x, y)), self.link(v, u)
            self.wires = [*x, *y, *u, *v, *a, *b]
            self.finish([proper, self.different(a, b)])
        elif name == "suffix":
            s, u, v = x
            z = s, self.choose(s, u, v), self.choose(s, v, u)
            a, b = self.link(x, z), self.link(y, z)
            self.wires = [*x, *y, *z, *a, *b]
            self.finish([proper, self.any([self.any(a), self.xor(self.different(x, y), self.any(b))])])
        else:
            raise ValueError(name)


class Ring(Fan):
    """A proper five-cycle. A bit reads equality across a spoke."""

    def __init__(self, terms):
        super().__init__(terms, "ring")
        c = [(i, i+1) for i in range(2, 12, 2)]
        proper = -self.any(-self.different(c[i], c[i-1]) for i in range(5))
        bits = [-self.different(c[i-1], c[(i+1) % 5]) for i in range(5)]
        seen = [self.any(self.both(x if u else -x, y if v else -y) for x, y in c)
                for u in (0, 1) for v in (0, 1)]
        room = self.any(-x for x in seen)
        states = []
        turn = -1, -1, -1
        for bit in bits:
            turn = self.link(turn, (bit, 1, -1))
            states.extend(turn)
        closed = -self.any(turn)
        self.wires = [*bits, *seen, room, *states, closed]
        self.finish([proper, self.xor(room, closed)])
        one = self.any(bits)
        self.broken = terms.neg(terms.conjoin([self.sym(t) for t in (proper, one, -room)]))


def direct(w, n):
    b = [(w >> i) & 1 for i in range(10)]

    def item(j):
        return b[j], (b[j+1] - b[j+2]) % 3

    def times(p, q):
        s, i = p
        r, j = q
        return s ^ r, (i + (-1)**s * j) % 3

    def encode(*fields):
        return [v for s, i in fields for v in (s, i == 1, i == 2)]

    def reverse(p):
        s, k = p
        return s, (1 + (-1)**s * (k-1)) % 3

    x, y, z = (item(k) for k in (0, 3, 6))
    proper = all(not (b[i+1] and b[i+2]) for i in ((0, 3, 6) if n == 0 else (0, 3)))
    if n == 0:
        u, v = times(x, y), times(y, z)
        a, e = times(u, z), times(x, v)
        return [proper, a != e], encode(x, y, z, u, v, a, e)
    if n == 1:
        u, v = reverse(x), reverse(y)
        a, e = reverse(times(x, y)), times(v, u)
        return [proper, a != e], encode(x, y, u, v, a, e)
    if n == 2:
        t = x[0], (-(-1)**x[0] * x[1]) % 3
        a, e = times(x, t), times(y, t)
        return [proper, a != (0, 0) or (x != y) != (e != (0, 0))], encode(x, y, t, a, e)
    c = [2*b[i] + b[i+1] for i in range(0, 10, 2)]
    proper = all(c[i] != c[i-1] for i in range(5))
    bits = [c[i-1] == c[(i+1) % 5] for i in range(5)]
    room = len(set(c)) < 4
    states = []
    s = t = 0
    for bit in bits:
        t = (t + (-1)**s) % 3
        s ^= bit
        states.append((s, t))
    closed = s == t == 0
    return [proper, room != closed], [*bits, *(i in c for i in range(4)), room,
                                       *encode(*states), closed]


def readback(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    require(len(cases) == 4, "number of assertions")

    def gates(t, row):
        if len(row) == 1:
            require(t == row[0], "guard")
        else:
            x, y = parts(t)
            m = (len(row)+1)//2
            gates(x, row[:m])
            gates(y, row[m:])

    for n, case in enumerate(cases):
        expected = [direct(w, n) for w in range(1024)]
        for k, row in enumerate([case.constraints, case.wires]):
            targets = zip(*(e[k] for e in expected), strict=True)
            for x, column in zip(row, targets, strict=True):
                value = read(case.symbols[abs(x)]) ^ (full if x < 0 else 0)
                require(value == sum(int(b) << t for t, b in enumerate(column)), "wire")
        gates(neg(case.goal), list(map(case.sym, case.constraints)))
        require(read(case.goal) == full, "law")
    expect = 0
    for w in range(1024):
        (proper, _), fields = direct(w, 3)
        if not (proper and any(fields[:5]) and not fields[9]):
            expect |= 1 << w
    require(read(cases[3].broken) == expect != full, "one repeated colour does not suffice")


def main(um, bridge, dk, folder):
    def laws(t):
        return [Group(t, label) for label in ("compose", "reverse", "suffix")] + [Ring(t)]

    prove_laws(um, bridge, dk, folder, 4, laws, readback, lambda c: c[3].broken)
    measure(um, folder)
    broken_join(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for argument in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(argument, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
