"""Local rules for implementing edge requests on interfaces of a binary field."""

from argparse import ArgumentParser
from pathlib import Path

from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require
from rim_floor import Rim


class Triangle(Rim):
    """Three old colours, three interface increments, one initial phase."""

    def __init__(self, terms):
        super().__init__(terms, "triangle")
        s, w, a, root = range(2, 5), range(5, 8), range(8, 11), 11
        edges = range(3)
        xor = self.xor

        def gradient(b):
            return [xor(b[i], b[(i+1) % 3]) for i in edges]

        def some(x, y):
            return self.any([x, y])

        ds, dw = gradient(s), gradient(w)
        proper = self.all_of(some(ds[i], dw[i]) for i in edges)
        internal = self.all_of(some(ds[i], -a[i]) for i in edges)
        parallel = self.all_of(some(ds[i], -xor(a[i-1], a[(i+1) % 3])) for i in edges)
        weak = self.both(proper, internal)
        phase = [root, xor(root, a[0]), xor(root, a[2])]
        dt = gradient(phase)
        new = gradient([xor(w[i], phase[i]) for i in edges])
        bad = self.any([xor(dt[i], a[i]) for i in edges] +
                       [-some(ds[i], new[i]) for i in edges])
        self.control = terms.neg(self.sym(self.both(weak, bad)))
        self.finish([self.both(weak, parallel), bad])


class Interface(Rim):
    """Two edge requests between the same two regions."""

    def __init__(self, terms):
        super().__init__(terms, "interface")
        x, y, i, j, a, b, t, u, v, w = range(2, 12)
        xor = self.xor
        first = -xor(xor(xor(x, t), xor(y, u)), a)
        same_left, same_right = -xor(t, v), -xor(u, w)
        agrees = -xor(xor(a, xor(x, y)), xor(b, xor(i, j)))
        second = -xor(xor(xor(i, v), xor(j, w)), b)
        bad = xor(agrees, second)
        weak = self.both(same_left, first)
        self.control = terms.neg(self.sym(self.both(weak, bad)))
        self.finish([self.both(weak, same_right), bad])


def obligations(code):
    bits = tuple(code >> k & 1 for k in range(10))
    s, old, par, start = bits[:3], bits[3:6], bits[6:9], bits[9]
    verts = range(3)
    initial = set(zip(s, old, strict=True))
    # Read the increments as a partial function of the two regions.
    across = {par[i] for i in verts if s[i] != s[(i+1) % 3]}
    legal = all(not par[i] for i in verts if s[i] == s[(i+1) % 3])
    phase = (start, start ^ par[0], start ^ par[2])
    image = {(s[i], old[i] ^ phase[i]) for i in verts}
    fail = len(image) < 3 or (phase[1] ^ phase[2]) != par[1]
    yield len(initial) == 3 and legal and len(across) <= 1, fail

    x, y, i, j, a, b, t, u, v, w = bits
    legal = t == v and u == w and (t ^ u) == (a ^ x ^ y)
    disagree = (a ^ b) != (x ^ i ^ y ^ j)
    violation = (v ^ w) != (b ^ i ^ j)
    yield legal, disagree != violation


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
        return [Triangle(terms), Interface(terms)]

    prove_laws(um, bridge, dk, folder, 4, cases, inspect, lambda laws: laws[1].control)
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
