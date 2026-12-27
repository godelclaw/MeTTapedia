"""An exact two-path phase test for the three possible closures of four ends.

The first four bits name the two paths. The next four are trial colours
at their free ends. The last two are arbitrary choices of path flips.
The hexagon uses a-d and b-c. Only equality of colours and simultaneous
flips on whole paths enter the Boolean claim.
"""

import shutil
from argparse import ArgumentParser
from itertools import combinations, product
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


ORDERS = ((0, 1, 2, 3), (0, 1, 3, 2), (0, 2, 3, 1))


class Closure(Law):
    def __init__(self, terms, n):
        super().__init__(terms, f"paths{n}")
        require(len(terms.inputs) == 10, "two labels per end and two switches")
        p = [2+i for i in ORDERS[n]]
        q = [i+4 for i in p]
        self.wires = [self.sym(i) for i in p+q+[10, 11]]
        same = -self.xor(p[0], p[3])
        agree = -self.xor(q[0], q[3])
        even = -self.xor(self.xor(q[0], q[3]), self.xor(q[1], q[2]))
        allowed = self.both(even, -self.both(same, -agree))
        pairs = self.any([self.both(i, j) for i, j in combinations(p, 2)])
        triples = self.any([self.both(self.both(i, j), k)
                            for i, j, k in combinations(p, 3)])
        guard = self.both(pairs, -triples)

        def closes(t):
            return -self.any([self.xor(t[0], t[3]), self.xor(t[1], t[2])])

        # If the first two stubs to join disagree, flip the entire path
        # of the first stub. An arbitrary other choice tests necessity.
        chosen = [self.xor(j, self.both(-agree, -self.xor(i, p[0])))
                  for i, j in zip(p, q)]
        other = [self.xor(j, self.any([self.both(-i, 10), self.both(i, 11)]))
                 for i, j in zip(p, q)]
        good, trial = closes(chosen), closes(other)
        self.fields = [self.sym(t) for t in (guard, allowed, good, trial, *chosen)]
        self.finish([guard, self.any([self.both(allowed, -good), self.both(trial, -allowed)])])
        if n == 0:
            self.broken = terms.neg(terms.conjoin([self.sym(t) for t in (guard, even, -good)]))


def decode(raw, cases, width=10):
    require(width in (10, 20), "two equal input trees")
    end = 24 + 32*unpack_from("<Q", raw, 16)[0]
    goal = unpack_from("<QQQ", raw, end)[2]
    definitions = {t: (op, x, y) for t, op, x, y in
                   iter_unpack("<4Q", raw[24 + 32*22:end])}
    full = (1 << (1 << width)) - 1
    bits = list(columns(width))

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
    require(len({c.goal for c in cases}) == len(cases), "distinct pairings")
    half = width // 2
    memo = {0: tree(bits[:half]), 1: tree(bits[half:]), TRUE: full, FALSE: 0}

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

    def neg(t):
        op, x, y = definitions[t]
        require(op == NOT and x == y, "negation node")
        return x

    def parts(t):
        op, x, y = definitions[t]
        require(op == AND, "conjunction node")
        return x, y

    return read, neg, parts, full


def readback(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    require(len(cases) == 3, "all pairings")
    for case, (a, b, c, d) in zip(cases, ORDERS, strict=True):
        expected = [0]*8
        broken = 0
        for word in range(1024):
            path = [(word >> i) & 1 for i in range(4)]
            colour = [(word >> (4+i)) & 1 for i in range(4)]
            flip = [(word >> (8+i)) & 1 for i in range(2)]

            def works(f):
                t = [colour[i] ^ f[path[i]] for i in range(4)]
                return t[a] == t[d] and t[b] == t[c]

            guard = sum(path) == 2
            possible = any(works(f) for f in product(range(2), repeat=2))
            choice = [0, 0]
            choice[path[a]] = int(colour[a] != colour[d])
            chosen = [colour[i] ^ choice[path[i]] for i in (a, b, c, d)]
            if guard and sum(colour) % 2 == 0 and not possible:
                broken |= 1 << word
            for i, flag in enumerate([guard, possible, works(choice), works(flip), *chosen]):
                expected[i] |= flag << word

        values = list(map(read, case.fields))
        require(values[0] == expected[0], "two paths")
        require(all((v ^ e) & values[0] == 0 for v, e in zip(values, expected)),
                "existence, chosen witness and necessity")
        hyp, failure = parts(neg(case.goal))
        require(hyp == case.fields[0], "premise")
        forward, backward = parts(neg(failure))
        allowed, missed = parts(neg(forward))
        trial, denied = parts(neg(backward))
        require([allowed, neg(missed), trial] == case.fields[1:4] and neg(denied) == allowed,
                "same criterion in both directions")
        target = ((expected[1] & ~expected[2]) | (expected[3] & ~expected[1]))
        require(not ((read(failure) ^ target) & expected[0]), "both directions")
        require(read(case.goal) == full and not read(case.bad), "exact closure")
        if case is cases[0]:
            require(read(case.broken) ^ full == broken != 0, "odd closed path")
            print("labelled inputs", expected[0].bit_count(), "bad parity-only inputs",
                  broken.bit_count())


def main(um, bridge, dk, folder):
    direct, shared = folder / "direct", folder / "shared"
    cases = []
    transport = None

    def make(terms):
        nonlocal transport
        cases.extend(Closure(terms, i) for i in range(3))
        c = cases[0]
        transport = Reindex(terms, ((c.goal, t.goal, t.wires) for t in cases[1:]))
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
