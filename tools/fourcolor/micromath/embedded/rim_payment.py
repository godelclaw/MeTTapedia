"""Two overlapping instances of the joint rim payment law."""

import shutil
from argparse import ArgumentParser
from pathlib import Path

from compose import link
from pentagon_laws import wrong_projection
from reindex import Reindex
from replay import rejected, verify
from layer_laws import Law
from midpoint import prove_laws
from phase_splice_law import decode
from port_laws import measure
from readback import require


class Payment(Law):
    """Three pentagon flags and the two incoming payments in unary."""

    def __init__(self, terms, i):
        super().__init__(terms, "payment" + str(i))
        p, q, r = range(2+i, 5+i)
        x = list(range(6+2*i, 8+2*i))
        y = list(range(8+2*i, 10+2*i))

        def credit(a, b, amount):
            # Two minus b at a pentagon, zero before one, otherwise amount.
            return [self.any([self.both(a, bit), self.both(-a, self.both(-b, t))])
                    for bit, t in zip((1, -b), amount)]

        def at_least(k, row):
            ge = [1] + [-1]*k
            for bit in row:
                for j in range(k, 0, -1):
                    ge[j] = self.any([ge[j], self.both(bit, ge[j-1])])
            return ge[k]

        inside = -self.both(q, self.any(y))
        edge = -at_least(3, x+y)
        loose = self.both(inside, edge)
        legal = self.both(loose, -self.both(p, r))
        cost = [q]*3 + y + credit(p, q, x)
        excess = at_least(5, cost + [-t for t in credit(q, r, y)])
        self.finish([legal, excess])
        self.control = terms.neg(self.sym(self.both(loose, excess)))


def inspect(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    pairs = [tuple(map(read, parts(neg(c.goal)))) for c in cases]

    def carry(p, q, x):
        if p:
            return 2-q
        return 0 if q else x

    for code in range(1024):
        bits = [code >> j & 1 for j in range(10)]
        pay = [sum(bits[j:j+2]) for j in (4, 6, 8)]
        for i, (legal, excess) in enumerate(pairs):
            p, q, r = bits[i:i+3]
            x, y = pay[i:i+2]
            ok = p+r <= 1 and q*y == 0 and x+y <= 2
            over = 3*q + y + carry(p, q, x) > 2 + carry(q, r, y)
            require((legal >> code) & 1 == ok, "rim hypotheses")
            require((excess >> code) & 1 == over, "extra unit")
    require(all(read(c.goal) == full for c in cases), "both windows")
    require(read(cases[0].control) != full, "missing distance-two exclusion")


def main(um, bridge, dk, folder):
    direct, shared = folder / "direct", folder / "shared"
    cases = []
    transport = None

    def make(terms):
        nonlocal transport
        cases.extend(Payment(terms, i) for i in range(2))
        left, right = cases
        # Rotate four pentagon flags one place and three pairs of bits one pair.
        wires = [left.sym(i) for i in (3, 4, 5, 2, 8, 9, 10, 11, 6, 7)]
        transport = Reindex(terms, [(left.goal, right.goal, wires)])
        return cases

    prove_laws(um, bridge, dk, direct, 4, make, inspect, lambda laws: laws[0].control)
    shared.mkdir()
    for name in ("join", "challenge.umd", "all.umd"):
        shutil.copy2(direct / name, shared / name)
    left = cases[0]
    (shared / left.n).mkdir()
    shutil.copy2(direct / left.n / "proof.ump", shared / left.n / "proof.ump")
    root = left.terms.conjoin([t.goal for t in cases])
    require(left.terms.dump(root) == (shared / "challenge.umd").read_bytes(), "same target")
    steps = link(bridge, dk, shared, [left], root, derived=transport)
    print(steps, "linking instructions", verify(um, shared, shared / "all.ump"))
    rejected(um, direct / "broken", shared / "all.ump")
    wrong_projection(um, shared, steps)
    for output in (direct, shared):
        measure(um, output)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
