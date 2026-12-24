"""An opening on a nine-cycle at every possible position of the mark.

The two bits per vertex say which of two disjoint circuits contains it.
Neither bit marks a vertex of a spare circuit. The first nine positions
follow the rim. The last is the far endpoint of the original mark.
"""

import shutil
from argparse import ArgumentParser
from itertools import product
from pathlib import Path
from struct import iter_unpack, unpack_from

from circuit import AND, FALSE, LEFT, NOT, RIGHT, TRUE
from compose import link
from layer_laws import Law
from midpoint import prove_laws
from pentagon_laws import wrong_projection
from phase_width import columns
from port_laws import measure
from readback import require
from reindex import PAIR, Reindex
from replay import rejected, verify


class Nine(Law):
    def __init__(self, terms, n):
        super().__init__(terms, f"nine{n}")
        require(len(terms.inputs) == 20, "two circuit memberships on ten vertices")
        p = [(i+n) % 9 for i in range(9)] + [9]
        self.wires = [self.sym(2+i+offset) for offset in (0, 10) for i in p]
        a, b = [2+i for i in p], [12+i for i in p]
        bad = [self.both(a[i], b[i]) for i in range(10)]
        bad += [-a[0], -a[1], -a[8], -b[9], -self.any(b[2:8])]
        # Between successive matching edges, the two ends of the
        # shared edge lie on the same complementary circuit.
        bad += [self.xor(row[i], row[i+1]) for row in (a, b) for i in (2, 4, 6)]
        self.basic = -self.any(bad)
        self.guard = self.both(self.basic, self.any(a[2:8]))
        self.choices = [self.any([self.both(a[i], b[i+1]), self.both(b[i], a[i+1])])
                        for i in (1, 3, 5, 7)]
        self.finish([self.guard, -self.any(self.choices)])
        if n == 0:
            self.broken = terms.neg(terms.conjoin([self.sym(self.basic),
                                                  self.sym(-self.any(self.choices))]))


def readback(raw, cases):
    end = 24 + 32*unpack_from("<Q", raw, 16)[0]
    goal = unpack_from("<QQQ", raw, end)[2]
    definitions = {t: (op, x, y) for t, op, x, y in
                   iter_unpack("<4Q", raw[24 + 32*22:end])}
    full = (1 << (1 << 20)) - 1
    bits = list(columns(20))

    def tree(row):
        if len(row) == 1:
            return row[0]
        mid = (len(row)+1)//2
        return tree(row[:mid]), tree(row[mid:])

    def joint(t, rows):
        if len(rows) == 1:
            require(t == rows[0].goal, "component")
            return
        op, x, y = definitions[t]
        require(op == AND, "joint challenge")
        mid = (len(rows)+1)//2
        joint(x, rows[:mid])
        joint(y, rows[mid:])

    joint(goal, cases)
    require(len({c.goal for c in cases}) == 9, "distinct positions")
    memo = {0: tree(bits[:10]), 1: tree(bits[10:]), TRUE: full, FALSE: 0}

    def read(t):
        if t not in memo:
            op, x, y = definitions[t]
            if op in (LEFT, RIGHT):
                require(x == y, "projection")
                memo[t] = read(x)[op-LEFT]
            elif op == NOT:
                require(x == y, "negation")
                memo[t] = read(x) ^ full
            elif op == AND:
                memo[t] = read(x) & read(y)
            elif op == PAIR:
                memo[t] = (read(x), read(y))
            else:
                require(op == FALSE, "unexpected operation")
                memo[t] = 0
        return memo[t]

    def child(t, op):
        r, x, y = definitions[t]
        require(r == op and (op != NOT or x == y), "formula shape")
        return x, y

    for n, case in enumerate(cases):
        # Build every admissible labelling directly. Equality of masks
        # compares the formula on all 2^20 assignments, including junk.
        basic = guard = broken = 0
        win = [0]*4
        for u, v, w in product("XYZ", repeat=3):
            word = "XX" + 2*u + 2*v + 2*w + "X"
            if "Y" not in word:
                continue
            order = word[-n:]+word[:-n]+"Y"
            idx = sum(1 << (i+offset) for i, t in enumerate(order)
                      for letter, offset in (("X", 0), ("Y", 10)) if t == letter)
            flag = 1 << idx
            basic |= flag
            if "X" in (u, v, w):
                guard |= flag
            if (u, v, w) == ("Z", "Y", "Z"):
                broken |= flag
            for k, i in enumerate((1, 3, 5, 7)):
                if set(word[i:i+2]) == {"X", "Y"}:
                    win[k] |= flag

        hyp, miss = child(child(case.goal, NOT)[0], AND)
        require(read(hyp) == guard and guard.bit_count() == 12, "near and far visits")
        require((read(miss) & basic) == broken, "pivot alternatives")
        left, fourth = child(miss, AND)
        pair, third = child(left, AND)
        first, second = child(pair, AND)
        for t, expected in zip((first, second, third, fourth), win, strict=True):
            require(~read(t) & basic == expected, "crossing at named edge")
        require(read(case.goal) == full and not read(case.bad), "existence")
        if n == 0:
            require(read(case.broken) ^ full == broken and broken.bit_count() == 1,
                    "drop fourth near vertex")
            print("labels", 1 << 20, "admitted", guard.bit_count(),
                  "without fourth near vertex", basic.bit_count())


def main(um, bridge, dk, folder):
    direct, shared = folder / "direct", folder / "shared"
    cases = []
    transport = None

    def make(terms):
        nonlocal transport
        cases.extend(Nine(terms, i) for i in range(9))
        c = cases[0]
        transport = Reindex(terms, ((c.goal, t.goal, t.wires) for t in cases[1:]))
        return cases

    prove_laws(um, bridge, dk, direct, 5, make, readback, lambda cs: cs[0].broken)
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
