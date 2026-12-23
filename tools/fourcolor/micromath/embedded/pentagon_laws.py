"""The ten pentagon exchanges, checked directly and by reusing two proofs.

A packed input carries four colours and a proposed Klein difference.
Each phase names the two singleton bounds, checks the one or two
interior positions and reads the new word on all five sites. Geometry
supplying the component and the count of full witnesses are in Lean.
"""
from argparse import ArgumentParser
from itertools import combinations, product
from pathlib import Path
from struct import iter_unpack, unpack_from
import shutil
import subprocess

from circuit import AND, FALSE, LEFT, NOT, RIGHT, TRUE
from compose import link
from layer_laws import Law
from midpoint import prove_laws
from port_laws import measure
from readback import require
from reindex import PAIR, Reindex
from replay import rejected, verify


ROWS = ("01231", "02131", "02031", "02301", "02321",
        "01321", "03121", "03021", "03201", "03231")
BOUNDS = ((0, 3), (1, 3), (1, 4), (2, 4), (0, 2))


def letters(t):
    return tuple(map(int, ROWS[t % 10]))


def order(t):
    l, r = BOUNDS[t % 5]
    w, v = letters(t), letters(t+1)
    return w[l], w[r], w[l+1], v[l+1]


class Exchange(Law):
    def __init__(self, terms, t):
        super().__init__(terms, f"phase{t}")
        self.t = t
        palette = [(i, i+1) for i in range(2, 10, 2)]
        a = (10, 11)
        l, r = BOUNDS[t % 5]
        self.length = r - l
        before, after = ([palette[j] for j in letters(i)] for i in (t, t+1))
        keys = [palette[i] for i in order(t)]

        def add(u, v):
            return tuple(self.xor(i, j) for i, j in zip(u, v, strict=True))

        def ne(u, v):
            return self.any(add(u, v))

        guards = [ne(x, y) for x, y in combinations(keys, 2)]
        guards.append(-ne(a, add(before[l], before[r])))
        bad = [-self.any(a)]
        # Read cyclically from the left bound so like intervals use
        # exactly the same circuit on reindexed inputs.
        for j in range(5):
            i = (l + j) % 5
            old = before[i]
            for k in (l, r):
                if i != k:
                    bad.append(-ne(old, before[k]))
            moved = l < i < r
            if moved and i != l+1:
                require(i == l+2, "long interval")
                bad.append(ne(add(before[l+1], old), a))
            bad.append(ne(add(old, a) if moved else old, after[i]))
        self.finish([*guards, self.any(bad)])

    def expected(self, values):
        names, a = values[:4], values[4]
        w, v = [[names[i] for i in letters(t)] for t in (self.t, self.t+1)]
        x, y = BOUNDS[self.t % 5]
        actual = [c ^ a if x < i < y else c for i, c in enumerate(w)]
        run = w[x+1:y]
        valid = (w.count(w[x]) == w.count(w[y]) == 1 and a != 0 and
                 (len(run) == 1 or len(run) == 2 and run[0] ^ run[1] == a))
        guards = [names[i] != names[j] for i, j in combinations(order(self.t), 2)]
        return [*guards, w[x] ^ w[y] == a, actual != v or not valid]


def readback(raw, cases):
    end = 24 + 32*unpack_from("<Q", raw, 16)[0]
    goal = unpack_from("<QQQ", raw, end)[2]
    definitions = list(iter_unpack("<4Q", raw[24 + 32*22:end]))
    require(goal == cases[0].terms.conjoin([c.goal for c in cases]), "wrong root")
    require(len({c.goal for c in cases}) == 10, "duplicate step")
    # Independent description of the domain by endpoints and adjacency.
    domain = {(0, a, b, c, 1) for a, b, c in product(range(4), repeat=3)
              if len({0, a, b, c, 1}) == 4 and 0 != a != b != c != 1}
    require({letters(t) for t in range(10)} == domain, "incomplete cycle")
    for bits in product(range(2), repeat=10):
        def tree(t):
            return (((t[0], t[1]), t[2]), (t[3], t[4]))

        values = tuple(2*x + y for x, y in zip(bits[::2], bits[1::2]))
        val = {0: tree(bits[:5]), 1: tree(bits[5:]), TRUE: 1, FALSE: 0}
        for z, op, i, j in definitions:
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
                require(op == FALSE, "unknown operation")
                val[z] = 0
        for c in cases:
            require(c.expected(values) == [val[c.sym(t)] for t in c.constraints], c.n)
            require(val[c.goal] and not val[c.bad], "invalid pulse")
        require(val[goal], "false conjunction")


def substitutions(terms, cases):
    bits = tuple(terms.inputs.values())
    for c in cases[2:]:
        first = cases[3 - c.length]
        rename = dict(zip(order(first.t), order(c.t), strict=True))
        wires = [bits[2*rename[i]+j] for i in range(4) for j in range(2)]
        yield first.goal, c.goal, wires + list(bits[-2:])


def wrong_projection(um, shared, steps):
    """Use the right projection at one left branch in the final checked stream."""
    from repack_micromath import read_proof, write_proof

    header, code = read_proof((shared / "all.ump").read_bytes())
    for i in range(len(code) - steps, len(code)):
        op, fields = code[i]
        # The pinned stock snapshot places the two pair equations at 3 and 4.
        if op == 6 and fields[0] == 3:
            code[i] = op, (4, *fields[1:])
            path = shared / "miswired.ump"
            path.write_bytes(write_proof(header, code))
            require(read_proof(path.read_bytes()) == (header, code), "control encoding")
            rejected(um, shared, path)
            return
    raise ValueError("no projection used")


def main(um, bridge, dk, folder):
    direct, shared = folder / "direct", folder / "shared"
    cases = []
    transport = None

    def broken(proofs):
        first = proofs[0]
        # An arbitrary nonzero difference need not fit the two bounds.
        failed = first.expected((0, 1, 2, 3, 1))
        require(all(failed[:6]) and not failed[6] and failed[7], "negative example")
        return first.terms.neg(first.terms.conjoin(
            [first.sym(t) for i, t in enumerate(first.constraints) if i != 6]))

    def make(terms):
        nonlocal transport
        cases.extend(Exchange(terms, t) for t in range(10))
        transport = Reindex(terms, substitutions(terms, cases))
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
    require(cases[0].terms.dump(root) == (shared / "challenge.umd").read_bytes(), "target")
    steps = link(bridge, dk, shared, cases[:2], root, derived=transport)
    print(steps, "linking instructions", verify(um, shared, shared / "all.ump"))
    rejected(um, direct / "broken", shared / "all.ump")
    wrong_projection(um, shared, steps)
    files = shared / "dedukti"
    source = (files / "Solution.dk").read_text()
    bad = source.replace(" Challenge.h3 ", " Challenge.h4 ", 1)
    require(source != bad, "missing source application")
    (files / "WrongLength.dk").write_text(bad)
    test = subprocess.run([dk, "check", "WrongLength.dk"], cwd=files, capture_output=True)
    require(test.returncode != 0, "wrong interval length accepted")
    for output in (direct, shared):
        measure(um, output)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for argument in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(argument, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
