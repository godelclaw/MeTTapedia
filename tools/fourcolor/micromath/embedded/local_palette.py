"""One exterior on which every complete solution uses all four shifts.

The disk and the old labels are read directly from the finite Lean
example. The proof uses two bits at every vertex, including the hole,
and two free bits for the candidate missing shift. The executable
test also follows an actual three-switch history.
"""

from argparse import ArgumentParser
from itertools import product
from pathlib import Path
import re
from struct import iter_unpack, unpack_from

from augment import check
from layer_laws import Law
from local_clock import disk, proper, unlock
from midpoint import prove_laws

HOLE = 28


def read_disk():
    source = (Path(__file__).resolve().parents[4] /
              'lean/fourcolor-classical/MettapediaFourColor/LocalPaletteDisk.lean').read_text()

    def read(prefix):
        raw = source.split(prefix, 1)[1].split('[', 1)[1].split(']', 1)[0]
        return tuple(map(int, re.findall(r'\d+', raw)))

    rows = read('def rows')
    old = read('def old')
    check(len(old) == len(rows) == 31)
    upper = []
    for i, mask in enumerate(rows):
        check(mask < (1 << 31) and not (mask >> i & 1))
        check(all((mask >> j & 1) == (row >> i & 1) for j, row in enumerate(rows)))
        upper.append(tuple(j for j in range(i+1, 31) if mask >> j & 1))
    g, rim = disk(upper, HOLE)
    c = {i: old[i] for i in g}
    check(proper(g, c))
    path, full = unlock(g, rim, c, hole=HOLE)
    check(len(path) == 3)
    print('shortest route', path, full)
    check({int(full[i]) ^ c[i] for i in g} == set(range(4)))
    return [(i, j) for i in range(31) for j in upper[i]], c


class Shift(Law):
    def __init__(self, terms, name, edges, c):
        super().__init__(terms, name)

        def bits(i):
            return 2+2*i, 3+2*i

        def diff(u, v):
            return self.any(self.xor(x, y) for x, y in zip(u, v))

        def shift(i):
            return tuple(self.xor(x, y) for x, y in zip(bits(i), bits(31)))

        if name == 'common':
            # A common translation on the two ends of an edge is harmless.
            a, b = diff(bits(0), bits(1)), diff(shift(0), shift(1))
            self.finish([self.any([a, b]), self.any([-a, -b])])
        else:
            legal = [diff(bits(i), bits(j)) for i, j in edges]
            avoid = [diff(shift(i), (2*(v & 1)-1, 2*(v >> 1)-1)) for i, v in c.items()]
            self.finish(legal + avoid)


def inspect(blob, cases):
    """Check each serialised constraint on its full local input space."""
    end = 24 + 32*unpack_from('<Q', blob, 16)[0]
    ops = {z: (op, x, y) for z, op, x, y in iter_unpack('<4Q', blob[24+32*22:end])}
    root = unpack_from('<QQQ', blob, end)[2]

    def assign(row):
        if len(row) == 1:
            return row[0]
        k = (len(row)+1)//2
        return assign(row[:k]), assign(row[k:])

    def visit(z, vals):
        if z in vals:
            return vals[z]
        op, x, y = ops[z]
        if op in (5, 6):
            check(x == y)
            return visit(x, vals)[op-5]
        if op == 2:
            check(x == y)
            return 1-visit(x, vals)
        check(op == 3)
        return visit(x, vals) & visit(y, vals)

    def meet(head, operands):
        if len(operands) == 1:
            check(head == operands[0])
            return
        op, x, y = ops[head]
        check(op == 3)
        k = (len(operands)+1)//2
        meet(x, operands[:k])
        meet(y, operands[k:])

    def truth(term, sites, expected):
        for choices in product(range(4), repeat=len(sites)):
            # An unrelated projection has no value and must fail evaluation.
            bits = [None]*84
            for site, value in zip(sites, choices):
                bits[2*site:2*site+2] = [value & 1, value >> 1]
            val = {0: assign(bits[:42]), 1: assign(bits[42:]), 8: 1}
            check(visit(term, val) == expected(*choices))

    meet(root, [a.goal for a in cases])
    for a in cases:
        check(ops[a.goal] == (2, a.bad, a.bad))
        meet(a.bad, [a.sym(w) for w in a.constraints])
    common, example = cases
    truth(common.sym(common.constraints[0]), [0, 1, 31],
          lambda x, y, d: x != y or (x ^ d) != (y ^ d))
    truth(common.sym(common.constraints[1]), [0, 1, 31],
          lambda x, y, d: x == y or (x ^ d) == (y ^ d))
    targets = [example.sym(w) for w in example.constraints]
    check(len(targets) == len(edges) + len(old))
    for (i, j), term in zip(edges, targets):
        truth(term, [i, j], lambda x, y: x != y)
    for (i, v), term in zip(old.items(), targets[len(edges):], strict=True):
        truth(term, [i, 31], lambda x, d: x ^ d != v)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    for argument in ('micromath', 'curriculum', 'dk', 'output'):
        parser.add_argument(argument, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    edges, old = read_disk()
    prove_laws(args.micromath, args.curriculum, args.dk, args.output, 8,
               lambda terms: [Shift(terms, n, edges, old) for n in ('common', 'disk')],
               inspect, lambda cases: cases[1].sym(cases[1].constraints[0]))
