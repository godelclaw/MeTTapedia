"""An exact two-pentagon reconnect test in both orientations.

The two paths use the same matching. The edge between the pentagons
may be blocked. In that case the last edge of the outer fork matters.
The ten tests use one set of labelled rim, spoke and fork positions.
"""

import shutil
from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path
from struct import iter_unpack, unpack_from

import networkx as nx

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


# Local edge indices are ij, jk, kl, lm, mi, ia, mb, ax, bx.
PATCH = ((0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (4, 6), (5, 7), (6, 7))


class Fork(Law):
    def __init__(self, terms, n):
        super().__init__(terms, f"fork{n}")
        require(len(terms.inputs) == 20, "pentagon slots")
        # Rim edges numbered by their positive start, then spokes,
        # then the two fork legs at each spoke, positive block first.
        p = [(n + (1 if n < 5 else -1)*i) % 5 for i in range(5)]
        rim = p if n < 5 else p[1:] + p[:1]
        directions = (10, 15) if n < 5 else (15, 10)
        slots = rim + [5+i for i in p] + [d+i for d in directions for i in p]
        require(sorted(slots) == list(range(20)), "labelling")
        self.wires = [self.sym(2+i) for i in slots]
        # a is outside i towards m, b is outside m towards i.
        t = [2+slots[i] for i in (0, 1, 2, 3, 4, 5, 9, 15, 14)]
        ij, jk, kl, lm, mi, ia, mb, ax, bx = t
        no_incident_pair = [-self.both(t[i], t[j]) for i, j in combinations(range(9), 2)
                            if set(PATCH[i]) & set(PATCH[j])]
        self.guard = -self.any([-kl, ij, ax] + [-v for v in no_incident_pair])
        self.short = -self.any([jk, ij, mi, lm])
        self.detour = -self.any([jk, ij, ia, ax, bx, mb, lm])
        self.test = self.any([-mi, -bx])
        self.path = self.any([self.short, self.detour])
        self.finish([self.guard, self.xor(self.test, self.path)])
        if n == 0:
            # Remove the test on bx and always declare a connection.
            self.broken = terms.neg(terms.conjoin([self.sym(self.guard), self.sym(-self.path)]))


def truth():
    """Compare with ordinary connectivity for every local edge subset."""
    masks = [0]*5
    for s in range(512):
        blocked = [e for i, e in enumerate(PATCH) if (s >> i) & 1]
        g = nx.Graph(PATCH)
        valid = nx.is_matching(g, blocked) and (2, 3) in blocked and \
            (0, 1) not in blocked and (5, 7) not in blocked
        g.remove_edges_from(blocked)
        short = nx.is_simple_path(g, [2, 1, 0, 4, 3])
        detour = nx.is_simple_path(g, [2, 1, 0, 5, 7, 6, 4, 3])
        test = (4, 0) not in blocked or (6, 7) not in blocked
        reach = nx.has_path(g, 2, 3)
        if valid:
            require(reach == test == (short or detour), "graph test")
        for i, b in enumerate((valid, short, detour, test, reach)):
            masks[i] |= int(b) << s
    return masks


def readback(raw, cases):
    # Each orientation refers to nine of the twenty input bits.
    end = 24 + 32*unpack_from("<Q", raw, 16)[0]
    goal = unpack_from("<QQQ", raw, end)[2]
    definitions = {t: (op, x, y) for t, op, x, y in
                   iter_unpack("<4Q", raw[24 + 32*22:end])}
    full = (1 << (1 << 9)) - 1
    bits = list(columns(9))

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
    require(len({c.goal for c in cases}) == 10, "distinct turns")
    guard, short, detour, test, reach = truth()
    for n, case in enumerate(cases):
        step = 1 if n < 5 else -1
        face = [(n % 5 + step*i) % 5 for i in range(5)]
        i, _, _, _, m = face
        rim = [next(v for v in (a, b) if (v+1) % 5 in (a, b))
               for a, b in zip(face, face[1:] + [i])]

        def leg(a, b):
            return (10 if (a+1) % 5 == b else 15) + a

        slots = rim + [5+i, 5+m, leg(i, m), leg(m, i)]
        idx = dict(zip(slots, bits, strict=True))
        values = [idx.get(j) for j in range(20)]
        memo = {0: tree(values[:10]), 1: tree(values[10:]), TRUE: full, FALSE: 0}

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

        # Read the implication and both sides of the comparison from
        # the serialized root. A constant true would also pass a truth table.
        def children(t, operation):
            op, x, y = definitions[t]
            require(op == operation and (op != NOT or x == y), "formula shape")
            return x, y

        antecedent, mismatch = children(children(case.goal, NOT)[0], AND)
        some, separate = children(mismatch, AND)
        negs = children(children(some, NOT)[0], AND)
        pos = children(children(separate, NOT)[0], AND)
        require(read(antecedent) == guard and guard, "matching and mark")
        require(tuple(map(read, pos)) == (test, short | detour), "comparison")
        require(tuple(map(read, negs)) == (full ^ test, full ^ (short | detour)), "negations")
        require(get(case.short) == short and get(case.detour) == detour, "both walks")
        require(get(case.test) == test and not (guard & (get(case.path) ^ reach)), "paths")
        require(read(case.goal) == full and not read(case.bad), "criterion")
        if n == 0:
            missing = guard & ~reach
            require(missing and read(case.broken) ^ full == missing, "drop last leg")
            print("local assignments", 512, "admitted", guard.bit_count(),
                  "blocked", missing.bit_count())


def main(um, bridge, dk, folder):
    direct, shared = folder / "direct", folder / "shared"
    cases = []
    transport = None

    def make(terms):
        nonlocal transport
        cases.extend(Fork(terms, i) for i in range(10))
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
