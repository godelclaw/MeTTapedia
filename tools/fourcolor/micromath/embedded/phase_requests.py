"""One region, ten successive pieces of a proposed route.

Each piece may demand zero, one, neither or both. The theorem
at each join checks when one choice serves every request so far.
A prefix substitution is a Boolean expression, not a renaming.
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


class Join(Law):
    def __init__(self, terms, n):
        super().__init__(terms, f"join{n}")
        require(len(terms.inputs) == 20 and 1 <= n < 10, "requests")
        # A zero in input 2j+r means that piece j requests r.
        a, b = [self.any([-q for q in range(2+j, 2+2*n, 2)]) for j in (0, 1)]
        x, y = -(2+2*n), -(3+2*n)
        self.left = (a, b)
        self.right = (x, y)
        self.cross = (self.both(a, y), self.both(b, x))
        self.local = self.both(-self.both(a, b), -self.both(x, y))
        self.possible = self.both(self.local, -self.any(self.cross))
        # Prefer zero unless there is a request for one.
        self.choice = self.any([b, y])
        self.use = [self.both(self.any([-zero, -self.choice]),
                              self.any([-one, self.choice]))
                    for zero, one in (self.left, self.right)]
        witness = self.both(*self.use)
        self.finish([self.any([self.possible, witness]), -self.both(self.possible, witness)])
        if n == 1:
            # Drop the mixed test that forbids zero followed by one.
            self.broken = terms.neg(terms.conjoin(
                [self.sym(self.local), self.sym(-self.cross[1]), self.sym(self.cross[0])]))
        self.wires = [self.sym(q) for q in (-a, -b, -x, -y, *range(6, 22))]


def readback(raw, cases):
    # Evaluate the serialized challenge on all assignments at once.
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
    require(len({c.goal for c in cases}) == 9, "distinct joins")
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

    def get(j):
        return read(case.symbols[abs(j)]) ^ (full if j < 0 else 0)

    for n, case in enumerate(cases, 1):
        a = b = 0
        for j in range(n):
            a |= full ^ bits[2*j]
            b |= full ^ bits[2*j+1]
        x, y = [full ^ t for t in bits[2*n:2*n+2]]
        require(tuple(map(get, case.left+case.right)) == (a, b, x, y), "requests")
        require(tuple(map(get, case.cross)) == (a & y, b & x), "mixed requests")
        local = full ^ ((a & b) | (x & y))
        require(get(case.local) == local, "local feasibility")
        allowed = (full ^ (a | x)) | (full ^ (b | y))
        choice = b | y
        require(get(case.possible) == allowed and get(case.choice) == choice, "decision")
        for bit, z, o in zip(case.use, (a, x), (b, y), strict=True):
            require(get(bit) == full ^ ((z & choice) | (o & ~choice)), "witness")
        require(not read(case.bad) and read(case.goal) == full, "join")
        if n == 1:
            expected = local & (a & y) & ~(b & x)
            require(expected and read(case.broken) ^ full == expected, "negative control")


def main(um, bridge, dk, folder):
    direct, shared = folder / "direct", folder / "shared"
    cases = []
    transport = None

    def make(terms):
        nonlocal transport
        cases.extend(Join(terms, i) for i in range(1, 10))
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
