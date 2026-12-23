"""Four-port laws with the two orientations proved separately or by reflection.

The two packed arguments each carry two Klein colours and a control bit.
A choice to switch belongs to a whole component. These Boolean laws
describe the local action. Lean proves which incidences switch together.
"""
from argparse import ArgumentParser
from itertools import product
from pathlib import Path
from statistics import median
from struct import iter_unpack, unpack_from
import shutil
import subprocess
import time

from circuit import AND, FALSE, LEFT, NOT, RIGHT, TRUE
from compose import link
from layer_laws import Law
from midpoint import prove_laws
from mirror import Reflection
from readback import require
from replay import rejected, verify


def orient(bits, right):
    if right:
        bits = bits[5:] + bits[:5]
    return (bits[:2], bits[2:4], bits[5:7], bits[7:9], bits[4], bits[9])


class Rule(Law):
    def __init__(self, terms, kind, right):
        super().__init__(terms, kind + ('Right' if right else 'Left'))
        self.kind, self.right = kind, right
        a, b, c, d, x, y = orient(tuple(range(2, 12)), right)

        def add(u, v):
            return tuple(self.xor(i, j) for i, j in zip(u, v, strict=True))

        def ne(u, v):
            return self.any(add(u, v))

        def switch(u, active):
            m = self.both(active, ne(u, d))
            return add(u, tuple(self.both(m, j) for j in d))

        live = [self.any(u) for u in (a, b, c, d)]
        if kind == 'finish':
            # Given four nonzero arms with zero total, the first pair
            # determines the entire completion, including the other pair.
            f = add(a, b)
            bad = self.any([-self.any(f), -ne(c, d), *(-ne(f, k) for k in (a, b, c, d))])
            self.finish([*live, -ne(f, add(c, d)), ne(a, b), bad])
        elif kind == 'stall':
            self.finish([*live, -ne(add(a, b), add(c, d)), -ne(a, b), ne(c, d)])
        elif kind == 'switch':
            # Two successive switches on a triple. The colour d is fixed.
            terms0 = (a, b, c)
            first = [switch(u, x) for u in terms0]
            second = [switch(u, y) for u in first]
            wrong = [ne(v, switch(u, self.xor(x, y))) for u, v in zip(terms0, second)]
            bad = self.any([*wrong, *(-self.any(u) for u in first),
                            -ne(first[0], first[1]), -ne(first[1], first[2]),
                            -ne(first[0], first[2])])
            self.finish([*live, ne(a, b), ne(b, c), ne(a, c), bad])
        elif kind == 'pivot':
            # The rim is 0 a b d a. In the return case only the last
            # arm switches. The new gap must again have c on its arms.
            last = switch(a, 1)
            bad = self.any([ne(last, b), ne(add(last, d), c),
                            ne(add(a, d), b), ne(add(b, d), c), self.any(add(d, d))])
            self.finish([*live, ne(a, b), ne(b, d), ne(a, d), -ne(c, a), bad])
        else:
            raise ValueError(kind)

    def expected(self, bits):
        a, b, c, d, x, y = orient(bits, self.right)
        a, b, c, d = (2*u + v for u, v in (a, b, c, d))
        live = [v != 0 for v in (a, b, c, d)]
        if self.kind == 'finish':
            f = a ^ b
            return [*live, f == c ^ d, a != b,
                    f == 0 or c == d or f in (a, b, c, d)]
        if self.kind == 'stall':
            return [*live, a ^ b == c ^ d, a == b, c != d]

        def swap(u, choose):
            return u ^ d if choose and u != d else u

        if self.kind == 'switch':
            first = [swap(u, x) for u in (a, b, c)]
            double = [swap(v, y) for v in first]
            return [*live, a != b, b != c, a != c,
                    double != [swap(u, x != y) for u in (a, b, c)] or set(first) != {1, 2, 3}]
        last = swap(a, True)
        row = tuple(v ^ d for v in (0, a, b, d, last))
        return [*live, a != b, b != d, a != d, c == a,
                last != b or row != (d, b, c, 0, c)]


def readback(raw, cases):
    end = 24 + 32*unpack_from('<Q', raw, 16)[0]
    goal = unpack_from('<QQQ', raw, end)[2]
    definitions = list(iter_unpack('<4Q', raw[24 + 32*22:end]))
    for bits in product(range(2), repeat=10):
        def tree(t):
            return (((t[0], t[1]), t[2]), (t[3], t[4]))

        val = {0: tree(bits[:5]), 1: tree(bits[5:]), TRUE: 1, FALSE: 0}
        for z, op, i, j in definitions:
            if op in (LEFT, RIGHT):
                require(i == j, 'projection')
                val[z] = val[i][op-LEFT]
            elif op == NOT:
                require(i == j, 'negation')
                val[z] = 1-val[i]
            elif op == AND:
                val[z] = val[i] & val[j]
            else:
                require(op in (TRUE, FALSE) and (i, j) == (1, 0), 'reflected constant')
                val[z] = val[op]
        for c in cases:
            require(c.expected(bits) == [val[c.sym(t)] for t in c.constraints], c.n)
            require(val[c.goal] and not val[c.bad], 'false law')
        require(val[goal], 'false conjunction')


def measure(um, folder):
    from repack_micromath import read_proof

    path = folder / 'all.ump'
    raw = path.read_bytes()
    size = len(subprocess.check_output(['zstd', '-q', '-3', '-T1', '-c'], input=raw))
    times = []
    for _ in range(5):
        start = time.perf_counter()
        reply = subprocess.check_output([um / 'check-solution', 'challenge.umd', path], cwd=folder)
        times.append(time.perf_counter() - start)
        require(reply.strip() == b'challenge proven', 'timed check')
    print(folder.name, len(read_proof(raw)[1]), 'instructions,', len(raw), 'bytes,', size,
          'zstd bytes, median of five checks', round(1000*median(times), 2), 'ms')


def main(um, bridge, dk, folder):
    direct, shared = folder / 'direct', folder / 'shared'
    cases = []

    def make(terms):
        terms.define(FALSE, 1, 0)
        terms.define(TRUE, 1, 0)
        for right in (False, True):
            cases.extend(Rule(terms, kind, right) for kind in ('finish', 'stall', 'switch', 'pivot'))
        # Allocate the negative control before freezing the common snapshot.
        broken(cases)
        return cases

    def broken(proofs):
        # Drop the common parity requirement. 1 2 | 3 3 cannot be filled.
        c = proofs[0]
        require(all(c.expected((0, 1, 1, 0, 0, 1, 1, 1, 1, 0))[i]
                    for i in (0, 1, 2, 3, 5, 6)), 'missing negative example')
        return c.terms.neg(c.terms.conjoin(
            [c.sym(t) for i, t in enumerate(c.constraints) if i != 4]))

    prove_laws(um, bridge, dk, direct, 4, make, readback, broken)
    shared.mkdir()
    for name in ('join', 'challenge.umd', 'all.umd'):
        shutil.copy2(direct / name, shared / name)
    for c in cases[:4]:
        (shared / c.n).mkdir()
        shutil.copy2(direct / c.n / 'proof.ump', shared / c.n / 'proof.ump')
    root = cases[0].terms.conjoin([c.goal for c in cases])
    require(cases[0].terms.dump(root) == (shared / 'challenge.umd').read_bytes(), 'target')
    mirror = Reflection(zip(cases[:4], cases[4:], strict=True))
    link(bridge, dk, shared, cases[:4], root, derived=mirror)
    print(verify(um, shared, shared / 'all.ump'))
    rejected(um, direct / 'broken', shared / 'all.ump')
    # A wiring error in just one orientation must fail before lowering.
    files = shared / 'dedukti'
    source = (files / 'Solution.dk').read_text()
    bad = source.replace(' y x source', ' x y source', 1)
    require(bad != source, 'missing reflected step')
    (files / 'WrongSide.dk').write_text(bad)
    test = subprocess.run([dk, 'check', 'WrongSide.dk'], cwd=files, capture_output=True)
    require(test.returncode != 0, 'wrong orientation accepted')
    for output in (direct, shared):
        measure(um, output)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    for argument in ('micromath', 'curriculum', 'dk', 'output'):
        parser.add_argument(argument, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
