"""Two anchored paths, with exact sets of reachable terminal colours.

Inputs are a proposed first colour, three shared anchor names and a
proposed last colour. Each path is read in order. A zero message means
either legal colour can be realised. Nonzero messages force one name.
"""

from argparse import ArgumentParser
from itertools import product
from pathlib import Path
from struct import iter_unpack, unpack_from
import shutil

from circuit import AND, FALSE, LEFT, NOT, RIGHT, TRUE
from compose import link
from layer_laws import Law
from midpoint import prove_laws
from pentagon_laws import wrong_projection
from port_laws import measure
from readback import require
from reindex import PAIR, Reindex
from replay import rejected, verify


# Positions in (start, A, B, C, end). The second path returns to C.
PATHS = ((1, 2, 3), (3, 2, 1, 2, 3))


class Prefix(Law):
    def __init__(self, terms, path, index):
        super().__init__(terms, f"path{len(path)}at{index}")
        self.path, self.index = path, index
        pair = [(i, i + 1) for i in range(2, 12, 2)]
        s, t = pair[0], pair[4]

        def ne(x, y):
            return self.any([self.xor(i, j) for i, j in zip(x, y, strict=True)])

        def legal(b, x):
            return self.both(self.any(x), ne(b, x))

        def step(b, p):
            return tuple(self.both(self.any(p), self.xor(i, j))
                         for i, j in zip(b, p, strict=True))

        def accepts(b, p, x):
            return self.both(legal(b, x), -self.both(self.any(p), ne(p, x)))

        a = pair[path[0]]
        if index == 0:
            self.args = (s, a, pair[2], pair[3], t)
            self.message = s
            self.finish([self.any(a), legal(a, s), self.xor(accepts(a, s, t), -ne(s, t))])
            return
        p = s
        for j in path[1:index]:
            p = step(pair[j], p)
        a, b = pair[path[index-1]], pair[path[index]]
        self.args = (p, a, b, pair[3], t)
        r = step(b, p)
        self.message = r
        bad_before = self.both(self.any(p), -legal(a, p))
        bad_after = self.both(self.any(r), -legal(b, r))
        colours = ((1, -1), (-1, 1), (1, 1))
        extend = self.any([self.both(accepts(a, p, x), ne(x, t)) for x in colours])
        true_end = self.both(legal(b, t), extend)
        self.finish([self.any(a), self.any(b), -bad_before,
                     self.any([bad_after, self.xor(accepts(b, r, t), true_end)])])

    def wires(self):
        return [self.sym(i) for pair in self.args for i in pair]


def unpack(bits, raw_defs):
    def tree(t):
        return (((t[0], t[1]), t[2]), (t[3], t[4]))

    val = {0: tree(bits[:5]), 1: tree(bits[5:]), TRUE: 1, FALSE: 0}
    for z, op, i, j in raw_defs:
        if op in (LEFT, RIGHT):
            require(i == j, "projection")
            val[z] = val[i][op-LEFT]
        elif op == NOT:
            require(i == j, "negation")
            val[z] = 1-val[i]
        elif op == AND:
            val[z] = val[i] & val[j]
        elif op == PAIR:
            val[z] = (val[i], val[j])
        else:
            require(op == FALSE, "unexpected operation")
            val[z] = 0
    return val


def readback(raw, cases):
    end = 24 + 32*unpack_from("<Q", raw, 16)[0]
    goal = unpack_from("<QQQ", raw, end)[2]
    definitions = list(iter_unpack("<4Q", raw[24 + 32*22:end]))
    require(goal == cases[0].terms.conjoin([c.goal for c in cases]), "root")
    require(len({c.goal for c in cases}) == sum(map(len, PATHS)), "distinct prefixes")
    colours = {1, 2, 3}
    witness = False
    for bits in product(range(2), repeat=10):
        val = unpack(bits, definitions)
        words = tuple(2*x + y for x, y in zip(bits[::2], bits[1::2]))
        s, t = words[0], words[4]

        def code(c, pair):
            i, j = pair
            return 2*val[c.sym(i)] + val[c.sym(j)]

        for c in cases:
            row = [words[j] for j in c.path[:c.index+1]]
            b = row[-1]
            r = code(c, c.message)
            possible = colours - {b}
            claimed = possible if r == 0 else {r} & possible
            if c.index == 0:
                expected = [bool(b), s in possible, (t in claimed) != (s == t)]
                require(r == s, "start")
            else:
                a = row[-2]
                p = code(c, c.args[0])
                left = colours - {a} if p == 0 else {p} - {a}
                actual = {y for x in left for y in possible if x != y}
                expected = [bool(a), bool(b), p != a or not p,
                            bool(r) and r == b or (t in claimed) != (t in actual)]
                require(r == (p ^ b if p else 0), "update")
            require(expected == [val[c.sym(w)] for w in c.constraints], "premise or conclusion")
            require(val[c.goal] and not val[c.bad], "failed equation")
            if c is cases[1] and words == (1, 2, 0, 3, 1):
                require(expected == [True, False, True, True], "negative example")
                witness = True
            # Independent reachability, without the message recurrence.
            if all(row) and s in colours - {row[0]}:
                actual = {s}
                for anchor in row[1:]:
                    actual = {y for x in actual for y in colours - {anchor, x}}
                require(actual == claimed, "lost a terminal witness")
        require(val[goal], "false conjunction")
    require(witness, "missing zero-anchor control")


def main(um, bridge, dk, folder):
    direct, shared = folder / "direct", folder / "shared"
    cases = []
    transport = None

    def broken(proofs):
        # The step would be false with b = 0. Take a = red and p = t = blue.
        c = proofs[1]
        return c.terms.neg(c.terms.conjoin([c.sym(t) for i, t in enumerate(c.constraints) if i != 1]))

    def make(terms):
        nonlocal transport
        cases.extend(Prefix(terms, path, j) for path in PATHS for j in range(len(path)))
        transport = Reindex(terms, ((cases[int(c.index > 0)].goal, c.goal, c.wires())
                                    for c in cases[2:]))
        broken(cases)
        return cases

    prove_laws(um, bridge, dk, direct, 4, make, readback, broken)
    shared.mkdir()
    for name in ("join", "challenge.umd", "all.umd"):
        shutil.copy2(direct / name, shared / name)
    for c in cases[:2]:
        (shared / c.n).mkdir()
        shutil.copy2(direct / c.n / "proof.ump", shared / c.n / "proof.ump")
    root = cases[0].terms.conjoin([c.goal for c in cases])
    require(cases[0].terms.dump(root) == (shared / "challenge.umd").read_bytes(), "same target")
    steps = link(bridge, dk, shared, cases[:2], root, derived=transport)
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
