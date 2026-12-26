"""Two alternating fillings of a six-port boundary.

Use six trial stub colours in cyclic order, three independent path
switches and one choice of filling. Each filling joins consecutive
ends in pairs. A path has two ends of the same colour or of different
colours. Reversing the phase flips both ends at once.
"""

import shutil
from argparse import ArgumentParser
from itertools import product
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


def matchings(ports):
    if not ports:
        yield ()
        return
    for i in range(1, len(ports)):
        for rest in matchings(ports[1:i]+ports[i+1:]):
            yield ((ports[0], ports[i]), *rest)


def rotated(pairs, k):
    return tuple(tuple((i+k) % 6 for i in pair) for pair in pairs)


def partition(pairs):
    return frozenset(frozenset(p) for p in pairs)


def joins(side):
    return [(i, (i+1) % 6) for i in range(side, 6, 2)]


def solve(path, stubs, side, xor, zero):
    """Propagate switches on a spanning forest of the three path labels."""
    flip = {}
    for root in range(3):
        if root in flip:
            continue
        flip[root] = zero
        todo = [root]
        while todo:
            u = todo.pop()
            for a, b in joins(side):
                if path[b] == u:
                    a, b = b, a
                v = path[b]
                if path[a] == u and v not in flip:
                    flip[v] = xor(flip[u], xor(stubs[a], stubs[b]))
                    todo.append(v)
    return [flip[i] for i in range(3)]


class Returns(Law):
    def __init__(self, terms, pairs, k, number):
        super().__init__(terms, f"ends{number}")
        require(len(terms.inputs) == 10, "six ends, three switches and one choice")
        self.pairs, self.k = rotated(pairs, k), k
        path = [next(j for j, p in enumerate(pairs) if i in p) for i in range(6)]
        t = [2+(i+k) % 6 for i in range(6)]
        self.wires = [self.sym(i) for i in t+[8, 9, 10, 11]]
        xor, both = self.xor, self.both
        delta = [xor(t[i], t[(i+1) % 6]) for i in range(6)]
        even = -xor(delta[0], xor(delta[2], delta[4]))
        opposed = self.any([both(delta[i], delta[(i+3) % 6])
                            for i in range(0, 6, 2)
                            if path[i] == path[i+1] and path[(i+3) % 6] == path[(i+4) % 6]])
        possible = both(even, -opposed)

        def closes(row, side):
            return -self.any([xor(row[a], row[b]) for a, b in joins(side)])

        def choose(bit, u, v):
            return self.any([both(-bit, u), both(bit, v)])

        plans = [solve(path, t, s, xor, -1) for s in (0, 1)]
        first = [xor(c, plans[0][p]) for c, p in zip(t, path)]
        second = -closes(first, 0)
        flips = [choose(second, x, y) for x, y in zip(*plans)]
        chosen = [xor(c, flips[p]) for c, p in zip(t, path)]
        good = choose(second, closes(chosen, 0), closes(chosen, 1))
        other = [xor(c, 8+p) for c, p in zip(t, path)]
        trial = choose(11, closes(other, 0), closes(other, 1))
        self.fields = [self.sym(x) for x in (possible, good, trial, second, *chosen)]
        # A counterexample rejects the plan when allowed or supplies a
        # working trial when forbidden.
        self.finish([self.any([-possible, -good]), self.any([possible, trial])])
        if number == 0:
            self.broken = terms.neg(terms.conjoin([self.sym(even), self.sym(-good)]))


def readback(raw, cases):
    read, neg, parts, full = decode(raw, cases)
    require(len(cases) == 15 and {partition(c.pairs) for c in cases} ==
            {partition(p) for p in matchings(tuple(range(6)))}, "all partitions")
    total = 0
    for case in cases:
        possible, good, trial, second, *chosen = map(read, case.fields)
        forward, backward = parts(neg(case.goal))
        allowed, works_plan = parts(neg(forward))
        denied, failed_trial = parts(neg(backward))

        def complementary(x, y):
            return neg(max(x, y)) == min(x, y)

        require(allowed == case.fields[0] and works_plan == case.fields[1]
                and complementary(failed_trial, case.fields[2]) and complementary(denied, allowed),
                "same criterion in both directions")
        broken = 0
        for word in range(1024):
            def bit(i):
                return (word >> i) & 1

            def val(column):
                return (column >> word) & 1

            def closes(row, side):
                return all(row[(i+side) % 6] == row[(i+side+1) % 6] for i in (0, 2, 4))

            def works(switches, side):
                row = [None]*6
                for j, pair in enumerate(case.pairs):
                    for i in pair:
                        row[i] = bit(i) ^ switches[j]
                return closes(row, side)

            exists = any(works(f, side) for f in product(range(2), repeat=3) for side in (0, 1))
            require(val(possible) == exists == val(good), "selection")
            row = [val(chosen[(i-case.k) % 6]) for i in range(6)]
            require(all(row[i] ^ row[j] == bit(i) ^ bit(j) for i, j in case.pairs),
                    "one switch per path")
            require(closes(row, (val(second)+case.k) % 2) == exists, "chosen colours")
            require(val(trial) == works([bit(i) for i in (6, 7, 8)], (bit(9)+case.k) % 2),
                    "arbitrary switches and filling")
            if sum(bit(i) for i in range(6)) % 2 == 0 and not exists:
                broken |= 1 << word
        total += broken.bit_count()
        require(read(case.goal) == full and not read(case.bad), "exact closure")
        if case is cases[0]:
            require(read(case.broken) ^ full == broken != 0, "odd opposite returns")
    print("partition inputs", len(cases)*1024, "bad parity-only inputs", total)


def main(um, bridge, dk, folder):
    direct, shared = folder / "direct", folder / "shared"
    cases, roots = [], []
    transport = None

    def make(terms):
        nonlocal transport
        seen, instances = set(), []
        example = ((0, 1), (2, 5), (3, 4))
        for pairs in (example, *matchings(tuple(range(6)))):
            for k in range(6):
                key = partition(rotated(pairs, k))
                if key in seen:
                    continue
                seen.add(key)
                c = Returns(terms, pairs, k, len(cases))
                cases.append(c)
                if k == 0:
                    roots.append(c)
                else:
                    instances.append((roots[-1].goal, c.goal, c.wires))
        print("representatives", len(roots))
        transport = Reindex(terms, instances)
        return cases

    prove_laws(um, bridge, dk, direct, 4, make, readback, lambda cs: cs[0].broken)
    shared.mkdir()
    for name in ("join", "challenge.umd", "all.umd"):
        shutil.copy2(direct / name, shared / name)
    for c in roots:
        (shared / c.n).mkdir()
        shutil.copy2(direct / c.n / "proof.ump", shared / c.n / "proof.ump")
    terms = cases[0].terms
    root = terms.conjoin([t.goal for t in cases])
    require(terms.dump(root) == (shared / "challenge.umd").read_bytes(), "same target")
    steps = link(bridge, dk, shared, roots, root, derived=transport)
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
