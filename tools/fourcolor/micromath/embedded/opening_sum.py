"""Comparing the sum of three opening counts with any input, one digit at a time.

Choose one input X. The other two counts contribute side digits A,B.
A pair of carry wires encodes their total carry by addition. State
the comparison of output Y to X on the lower digits and whether the
two lower side blocks are nonzero. Read from low to high.
"""

from itertools import permutations
from argparse import ArgumentParser
from pathlib import Path
import shutil

from compose import link
from layer_laws import Law
from midpoint import prove_laws
from pentagon_laws import wrong_projection
from phase_splice_law import decode
from port_laws import measure
from readback import require
from reindex import Reindex
from replay import rejected, verify


ORDERS = tuple(permutations(range(3)))


class OpeningSum(Law):
    def __init__(self, terms, order):
        super().__init__(terms, "at" + "".join(map(str, order)))
        x, a, b = [2+i for i in order]
        d, e, less, more, side_a, side_b, y = range(5, 12)
        self.rename = [self.sym(k) for k in (x, a, b, *range(5, 12))]

        def add(i, j, k):
            t = self.xor(i, j)
            return self.xor(t, k), self.any([self.both(i, j), self.both(k, t)])

        def valid(c1, c2, lt, gt, l, r):
            c, s = self.any([c1, c2]), self.any([l, r])
            # With carry, a side block contributed. Without carry,
            # the output already dominates X, strictly iff a side did.
            below = self.both(-lt, -self.xor(gt, s))
            return self.both(-self.both(lt, gt),
                             self.any([self.both(c, s), self.both(-c, below)]))

        t, d1 = add(x, a, d)
        out, e1 = add(t, b, e)
        eq = -self.xor(x, y)
        lo = self.any([self.both(x, -y), self.both(eq, less)])
        hi = self.any([self.both(-x, y), self.both(eq, more)])
        sa = self.any([side_a, a])
        sb = self.any([side_b, b])
        before = valid(d, e, less, more, side_a, side_b)
        here = -self.xor(y, out)
        after = valid(d1, e1, lo, hi, sa, sb)
        self.observe = (before, here, after, d1, e1, lo, hi, sa, sb)
        self.finish([before, here, -after])
        dropped = self.both(self.both(before, here), -valid(d1, -1, lo, hi, sa, sb))
        self.broken = terms.neg(self.sym(dropped))


def readback(raw, cases):
    read, neg, _, full = decode(raw, cases, 10)
    require(len(cases) == len(ORDERS), "every ordering of the inputs")
    for case, order in zip(cases, ORDERS, strict=True):
        def wire(lit):
            return read(case.symbols[abs(lit)]) ^ (full if lit < 0 else 0)

        def invariant(carry, relation, positive):
            if carry:
                return bool(positive)
            return relation == int(bool(positive))

        observed = list(map(wire, case.observe))
        broken = read(neg(case.broken))
        require(broken and read(case.goal) == full, "second carry matters")
        for code in range(1024):
            bit = 1 << code
            values = [(code >> i) & 1 for i in range(10)]
            x, a, b = [values[i] for i in order]
            d, e, lt, gt, sa, sb, y = values[3:]
            lower = gt - lt
            before = not (lt and gt) and invariant(d+e, lower, sa+sb)
            total = x+a+b+d+e
            here = total % 2 == y
            d1 = (x+a+d) // 2
            e1 = total // 2 - d1
            lo, hi = ((lt, gt) if x == y else (x, y))
            l, r = (sa or a), (sb or b)
            after = not (lo and hi) and invariant(total // 2, hi-lo, l+r)
            expected = (before, here, after, d1, e1, lo, hi, l, r)
            require(tuple(bool(k & bit) for k in observed) == expected, "digit semantics")
            require(bool(broken & bit) == (before and here and not invariant(d1, hi-lo, l+r)),
                    "lost carry")

def main(um, bridge, dk, folder):
    direct, shared = folder / "direct", folder / "shared"
    cases = []
    transport = None

    def make(terms):
        nonlocal transport
        cases.extend(OpeningSum(terms, order) for order in ORDERS)
        transport = Reindex(terms, ((cases[0].goal, c.goal, c.rename) for c in cases[1:]))
        return cases

    prove_laws(um, bridge, dk, direct, 4, make, readback, lambda c: c[0].broken)
    shared.mkdir()
    for name in ("join", "challenge.umd", "all.umd"):
        shutil.copy2(direct / name, shared / name)
    first = cases[0]
    (shared / first.n).mkdir()
    shutil.copy2(direct / first.n / "proof.ump", shared / first.n / "proof.ump")
    root = first.terms.conjoin([c.goal for c in cases])
    require(first.terms.dump(root) == (shared / "challenge.umd").read_bytes(), "same target")
    steps = link(bridge, dk, shared, [first], root, derived=transport)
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
