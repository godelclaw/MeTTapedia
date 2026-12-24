"""Two exterior choices reverse on a protected turn around a pentagon.

Five overlapping applications use the same ten complete matchings.
An input bit distinguishes the two possible non-spoke edges at one
exterior vertex at one time. Geometry and the matching walk are in Lean.
"""

from argparse import ArgumentParser
from pathlib import Path
from struct import iter_unpack, unpack_from
import shutil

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


def samples(n):
    # The first mark is edge 2n. At times n+3 and n+1 respectively
    # these vertices use their spoke. Skip that time in each row.
    return ([(2*n % 5, n+j) for j in (0, 1, 2, 4, 5)] +
            [((2*n+1) % 5, n+j) for j in (0, 2, 3, 4, 5)])


SLOTS = sorted(set().union(*(samples(n) for n in range(5))))


class Lap(Law):
    def __init__(self, terms, n):
        super().__init__(terms, f"lap{n}")
        require(len(terms.inputs) == len(SLOTS) == 35, "joint input width")
        signals = [2 + SLOTS.index(x) for x in samples(n)]
        x, y = signals[:5], signals[5:]
        self.moves = [self.xor(row[j], row[j+1]) for row in (x, y) for j in range(4)]
        self.ends = [self.xor(row[0], row[-1]) for row in (x, y)]
        guards = [(-g if j in (2, 4) else g) for j, g in enumerate(self.moves)]
        self.finish(guards + [-self.both(*self.ends)])
        if n == 0:
            # Drop protection at the first exterior vertex.
            self.broken = terms.neg(terms.conjoin(
                [self.sym(q) for i, q in enumerate(self.constraints) if i != 2]))
        rename = dict(zip(samples(0), samples(n), strict=True))
        self.wires = [self.sym(2 + SLOTS.index(rename.get(x, x))) for x in SLOTS]


def readback(raw, cases):
    # Read each factor using ten independent variables. Reject any other
    # input dependency, even if its value cancels in the final equation.
    end = 24 + 32*unpack_from("<Q", raw, 16)[0]
    goal = unpack_from("<QQQ", raw, end)[2]
    definitions = {t: (op, x, y) for t, op, x, y in
                   iter_unpack("<4Q", raw[24 + 32*22:end])}
    full = (1 << 1024) - 1
    bits = list(columns(10))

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
    require(len({c.goal for c in cases}) == 5, "distinct applications")
    for n, case in enumerate(cases):
        # Reconstruct the two sets of observation times from rim incidence.
        keys = [(v, t) for v in (2*n % 5, (2*n+1) % 5) for t in range(n, n+6)
                if v != (2*t+4) % 5]
        table = dict(zip(keys, bits, strict=True))
        values = [table.get(key) for key in SLOTS]
        memo = {0: tree(values[:18]), 1: tree(values[18:]), TRUE: full, FALSE: 0}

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
            require(memo[t] is not None, "outside sample")
            return memo[t]

        def get(j):
            return read(case.symbols[abs(j)]) ^ (full if j < 0 else 0)

        ok = loose = full
        for i, bit in enumerate(case.moves):
            j = i + i//4
            change = bits[j] ^ bits[j+1]
            require(get(bit) == change, "transition")
            step = change if keys[j+1][1] == keys[j][1]+1 else full ^ change
            ok &= step
            if i != 2:
                loose &= step
        require(list(map(get, case.ends)) == [bits[0] ^ bits[4], bits[5] ^ bits[9]], "ends")
        require(ok.bit_count() == 4 and read(case.goal) == full and not read(case.bad),
                "protected return")
        if n == 0:
            expected = loose & ~(get(case.ends[0]) & get(case.ends[1]))
            require(expected and read(case.broken) ^ full == expected, "negative control")


def main(um, bridge, dk, folder):
    direct, shared = folder / "direct", folder / "shared"
    cases = []
    transport = None

    def make(terms):
        nonlocal transport
        cases.extend(Lap(terms, i) for i in range(5))
        c = cases[0]
        transport = Reindex(terms, ((c.goal, t.goal, t.wires) for t in cases[1:]))
        return cases

    prove_laws(um, bridge, dk, direct, 6, make, readback, lambda cs: cs[0].broken)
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
