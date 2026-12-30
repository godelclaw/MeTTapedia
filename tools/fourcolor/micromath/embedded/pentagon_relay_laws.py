"""An exact component test for exchanging the ends of a string.

Four sites carry arbitrary component names. Two are the ends of the fault,
the others have one old shade each. Compare the three connectivity tests
with the two possible choices after normalizing the fault on its ends.
"""

import shutil
from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path

from compose import link
from layer_laws import Law
from midpoint import prove_laws
from pentagon_laws import wrong_projection
from phase_splice_law import decode
from port_laws import measure
from readback import require
from reindex import Reindex
from replay import rejected, verify


PAIRS = tuple(combinations(range(4), 2))


class Relay(Law):
    def __init__(self, terms, pair):
        super().__init__(terms, "relay%d%d" % pair)
        self.pair = pair
        order = pair + tuple(i for i in range(4) if i not in pair)
        names = [(2+2*i, 3+2*i) for i in order]
        self.wires = [self.sym(i) for t in names for i in t] + [self.sym(10), self.sym(11)]
        xor, both, any_of = self.xor, self.both, self.any

        def same(i, j):
            return both(*[-xor(a, b) for a, b in zip(names[i], names[j], strict=True)])

        xy, xu, xv, yu, yv, uv = [same(*t) for t in PAIRS]
        different = xor(10, 11)
        anchored = any_of([both(xu, yv), both(xv, yu)])
        tests = [-xy, -both(uv, different), -both(anchored, -different)]
        success = -any_of([-t for t in tests])
        # Normalize the component bits at x and y to zero and one.
        # The choice at u determines the bit needed at v.
        def allowed(a):
            k = [-1, 1, a, xor(a, different)]
            return -any_of(both(same(i, j), xor(k[i], k[j])) for i, j in PAIRS)

        first, second = allowed(-1), allowed(1)
        possible = any_of([first, second])
        self.signals = [*tests, first, second, success, possible]
        self.finish([any_of([success, possible]), -both(success, possible)])
        if pair == PAIRS[0]:
            # Omitting the anchoring test incorrectly permits equal shades
            # at opposite ends of a forced split.
            self.broken = terms.neg(self.sym(xor(both(*tests[:2]), possible)))

    def evaluate(self, word):
        x, y = self.pair
        u, v = [i for i in range(4) if i not in self.pair]
        a, b, m, n = ((word >> (2*i)) & 3 for i in [x, y, u, v])
        d = (word >> 8 & 1) ^ (word >> 9)
        tests = [a != b, m != n or not d, {a, b} != {m, n} or bool(d)]
        # Independent semantics. Choose a bit for each component name,
        # even when some names are repeated or unused.
        ok = [False, False]
        for bits in range(16):
            i, j, s, t = [(bits >> k) & 1 for k in (a, b, m, n)]
            if i == 0 and j == 1 and (s ^ t) == d:
                ok[s] = True
        return [*tests, *ok, all(tests), any(ok)]


def readback(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    require(tuple(c.pair for c in cases) == PAIRS, "all choices of fault")

    def column(xs):
        return sum(int(x) << i for i, x in enumerate(xs))

    def signed(case, t):
        return read(case.symbols[abs(t)]) ^ (full if t < 0 else 0)

    for case in cases:
        table = [case.evaluate(w) for w in range(1024)]
        for wire, row in zip(case.signals, zip(*table, strict=True), strict=True):
            require(signed(case, wire) == column(row), "wrong truth column")
        require(parts(neg(case.goal)) == tuple(map(case.sym, case.constraints)), "conclusion")
        require(read(case.goal) == column(k == j for *_, k, j in table) == full, "law")
        if case is cases[0]:
            weakened = column(all(row[:2]) == row[-1] for row in table)
            require(read(case.broken) == weakened != full, "anchoring is necessary")


def main(um, bridge, dk, folder):
    direct, shared = folder / "direct", folder / "shared"
    cases = []
    transport = None

    def make(terms):
        nonlocal transport
        cases.extend(Relay(terms, pair) for pair in PAIRS)
        transport = Reindex(terms, ((cases[0].goal, c.goal, c.wires) for c in cases[1:]))
        return cases

    prove_laws(um, bridge, dk, direct, 4, make, readback, lambda cs: cs[0].broken)
    shared.mkdir()
    for name in ("join", "challenge.umd", "all.umd"):
        shutil.copy2(direct / name, shared / name)
    c = cases[0]
    (shared / c.n).mkdir()
    shutil.copy2(direct / c.n / "proof.ump", shared / c.n / "proof.ump")
    root = c.terms.conjoin([t.goal for t in cases])
    require(c.terms.dump(root) == (shared / "challenge.umd").read_bytes(), "same target")
    steps = link(bridge, dk, shared, cases[:1], root, derived=transport)
    print(steps, "linking instructions", verify(um, shared, shared / "all.ump"))
    rejected(um, direct / "broken", shared / "all.ump")
    wrong_projection(um, shared, steps)
    for output in (direct, shared):
        measure(um, output)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for argument in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(argument, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
