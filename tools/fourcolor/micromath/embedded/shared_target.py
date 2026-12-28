"""Local rules for two directed rounds and three missing spokes."""

from argparse import ArgumentParser
from pathlib import Path

from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from rim_floor import Rim


class Target(Rim):
    """Fixed last direction 01. First direction 10 or 11."""

    def __init__(self, terms):
        super().__init__(terms, "middle")
        x, y, z, w, a, b, c, d, f, live = range(2, 12)
        xor = self.xor

        def diff(u, v, s, t):
            return self.any([xor(u, s), xor(v, t)])

        # The middle high bit comes from the target. Its low bit
        # records the first change in the initial coordinates.
        m = xor(y, self.both(f, xor(a, x)))
        n = xor(w, self.both(f, xor(c, z)))
        old = diff(x, y, z, w)
        new = diff(a, b, c, d)
        changed = xor(x, z)
        clash = self.all_of([changed, -xor(xor(y, w), f), -xor(a, c), xor(b, d)])
        wrong = self.both(live, -xor(diff(a, m, c, n), clash))
        self.control = terms.neg(self.sym(self.both(old, wrong)))
        self.finish([self.both(old, new), wrong])


class Spokes(Rim):
    """Endpoint names, then the two endpoint offsets from each hub phase."""

    def __init__(self, terms):
        super().__init__(terms, "spokes")

        def at(lo, i):
            return self.both(lo if i & 1 else -lo, lo+1 if i & 2 else -lo-1)

        odd, consistent = [], []
        for i in range(3):
            u, v = 6+2*i, 7+2*i
            odd.append(self.xor(u, v))
            consistent.append(self.both(self.any([u, at(2, i)]), self.any([v, at(4, i)])))
        bad = self.all_of(consistent)
        self.control = terms.neg(self.sym(self.both(self.all_of(odd[:2]), bad)))
        self.finish([self.all_of(odd), bad])


def obligations(code):
    x, y, z, w, a, b, c, d, f, live = bits = tuple(code >> k & 1 for k in range(10))
    p, q = (2*x+y, 2*z+w), (2*a+b, 2*c+d)
    legal = p[0] != p[1] and q[0] != q[1]
    viable = any(i != j and (i ^ p[0]) in (0, 2+f) and (j ^ p[1]) in (0, 2+f)
                 and (i ^ q[0]) in (0, 1) and (j ^ q[1]) in (0, 1)
                 for i in range(4) for j in range(4))
    conflict = (p[0] ^ p[1]) == 2+f and (q[0] ^ q[1]) == 1
    yield legal, bool(live) and viable == conflict
    left, right = code & 3, (code >> 2) & 3
    phases = list(zip(bits[4::2], bits[5::2], strict=True))
    yield all(u != v for u, v in phases), all(
        (i == left or u) and (i == right or v) for i, (u, v) in enumerate(phases)
    )


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    expected = [[0, 0] for _ in cases]
    for code in range(1 << 10):
        for row, pair in zip(expected, obligations(code), strict=True):
            for i, value in enumerate(pair):
                row[i] |= value << code
    for case, (legal, bad) in zip(cases, expected, strict=True):
        x, y = parts(neg(case.goal))
        require(read(x) == legal and read(y) == bad, case.n + " statement")
        require(read(case.goal) == full, case.n + " implication")
        require(read(case.control) != full, case.n + " omitted condition")


def main(um, bridge, dk, folder):
    def cases(terms):
        return [Target(terms), Spokes(terms)]

    prove_laws(um, bridge, dk, folder, 4, cases, inspect, lambda laws: laws[1].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
