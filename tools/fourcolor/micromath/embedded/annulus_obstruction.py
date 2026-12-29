"""When can the petals between five binary corners be coloured?

The transfer calculation keeps the first and last petal together.
The formula on the other side mentions only equality and membership
in the second colour pair. Each side is read back independently.
"""
from argparse import ArgumentParser
from itertools import product
from pathlib import Path
import shutil

from compose import link
from midpoint import prove_laws
from pentagon_laws import wrong_projection
from phase_splice_law import decode
from port_laws import measure
from readback import require
from reindex import Reindex
from replay import rejected, verify
from rim_floor import Rim

CORNERS = ("00001", "00011", "00101")


class Annulus(Rim):
    def __init__(self, terms, shape, shift):
        super().__init__(terms, f"arc{shape}_{shift}")
        order = [(i+shift) % 5 for i in range(5)]
        hats = [(2*i+2, 2*i+3) for i in order]
        self.wires = [self.sym(t) for pair in hats for t in pair]
        u = list(map(int, CORNERS[shape]))
        mark = [b for a, b in hats]

        def same(i, j):
            return self.all_of(-self.xor(a, b) for a, b in zip(hats[i], hats[j], strict=True))

        def colour(i, x):
            a, b = hats[i]
            return self.both(a if x & 1 else -a, b if x & 2 else -b)

        proper = self.all_of(-colour(i, u[j]) for i in range(5)
                             for j in (i, (i+1) % 5))

        def allowed(i, c):
            return -1 if c in (u[i], u[(i+1) % 5]) else -colour(i, c)

        def finish_from(first):
            last = [allowed(0, c) if c == first else -1 for c in range(4)]
            for i in range(1, 5):
                last = [self.both(allowed(i, c), self.any(last[:c]+last[c+1:]))
                        for c in range(4)]
            return self.any(last[:first]+last[first+1:])

        fills = self.any(finish_from(c) for c in range(4))
        if shape == 0:
            blocked = self.any([
                same(3, 4), self.all_of([-mark[0], -mark[1], -mark[2]]),
                self.all_of([same(0, 4), same(1, 4), -mark[2]]),
                self.all_of([-mark[0], same(1, 3), same(2, 3)])])
        elif shape == 1:
            equal = self.any([self.both(-mark[0], -mark[1]),
                              self.both(same(0, 2), same(1, 2))])
            opposite = self.any([-mark[3], self.both(same(0, 4), same(1, 2))])
            blocked = self.any([self.both(same(2, 4), equal),
                                self.both(-same(2, 4), opposite)])
        else:
            blocked = self.any([-mark[0], same(1, 2), same(2, 3), same(3, 4)])
        self.fields = [self.sym(t) for t in (proper, fills, blocked)]
        self.finish([proper, -self.xor(fills, blocked)])
        self.broken = terms.neg(terms.conjoin([self.sym(proper),
                                               self.sym(self.xor(fills, blocked))]))


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    require(len(cases) == 15, "three spacings in five positions")
    for shape, corners in enumerate(CORNERS):
        u = list(map(int, corners))
        rows = [x for x in product(range(4), repeat=5)
                if all(c != x[(i+1) % 5] and c not in (u[i], u[(i+1) % 5])
                       for i, c in enumerate(x))]
        for shift in range(5):
            valid, good, refuse = 0, 0, 0
            for code in range(1024):
                v = [(code >> (2*((i+shift) % 5))) & 3 for i in range(5)]
                if any(c in (u[i], u[(i+1) % 5]) for i, c in enumerate(v)):
                    continue
                valid |= 1 << code
                if any(all(a != b for a, b in zip(x, v, strict=True)) for x in rows):
                    good |= 1 << code
                if shape == 0:
                    a, b = v[3:]
                    stopped = a == b or v[:3] in ([1, 1, 1], [1, a, a], [b, b, 1])
                elif shape == 1:
                    a, b = v[2], v[4]
                    if a == b:
                        stopped = v[:2] in ([1, 1], [a, a])
                    else:
                        stopped = v[3] == 0 or v[:2] == [b, a]
                else:
                    stopped = v[0] == 1 or v[1:] not in ([2, 3, 2, 3], [3, 2, 3, 2])
                if stopped:
                    refuse |= 1 << code
            require((good ^ refuse) == valid and good and refuse, "exact obstruction")
            case = cases[shape*5+shift]
            guard, test = parts(neg(case.goal))
            g, c, f = map(read, case.fields)
            require(guard == case.fields[0] and g == valid, "rim hypotheses")
            require((c & g) == good and (f & g) == refuse, "transfer and closed formula")
            require(read(test) == (full ^ c ^ f), "test must check both directions")
            require(read(case.goal) == full and read(case.broken) != full, "wrong polarity")
        print(corners, "proper hats", valid.bit_count(), "blocked", refuse.bit_count())


def main(um, bridge, dk, folder):
    direct, shared = folder / "direct", folder / "shared"
    cases = []
    transport = None

    def make(terms):
        nonlocal transport
        cases.extend(Annulus(terms, i, j) for i in range(3) for j in range(5))
        transport = Reindex(terms, ((cases[j-j%5].goal, row.goal, row.wires)
                                    for j, row in enumerate(cases) if j % 5))
        for case in cases:
            case.reversed = terms.conjoin([t.broken if t is case else t.goal for t in cases])
        return cases

    prove_laws(um, bridge, dk, direct, 4, make, inspect, lambda row: row[0].broken)
    shared.mkdir()
    for name in ("join", "challenge.umd", "all.umd"):
        shutil.copy2(direct / name, shared / name)
    sources = cases[::5]
    for case in sources:
        (shared / case.n).mkdir()
        shutil.copy2(direct / case.n / "proof.ump", shared / case.n / "proof.ump")
    terms = cases[0].terms
    root = terms.conjoin([case.goal for case in cases])
    require(terms.dump(root) == (shared / "challenge.umd").read_bytes(), "same target")
    steps = link(bridge, dk, shared, sources, root, derived=transport)
    print(steps, "linking instructions", verify(um, shared, shared / "all.ump"))
    wrong_projection(um, shared, steps)
    for j, case in enumerate(cases):
        bad = folder / ("reversed-" + str(j))
        bad.mkdir()
        raw = terms.dump(case.reversed)
        require(len(raw) == len(terms.dump(root)), "fixed declarations")
        (bad / "challenge.umd").write_bytes(raw)
        for output in (direct, shared):
            rejected(um, bad, output / "all.ump")
    for output in (direct, shared):
        measure(um, output)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
