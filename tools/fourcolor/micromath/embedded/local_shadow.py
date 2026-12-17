"""No bit survives the 17-vertex repair.

Use all 34 bits of an arbitrary candidate colouring. For the common
observation, independently choose two maps from four colours to bits.
For a split, test every input class against every pair of its members.
The graph was located using plantri (Brinkmann and McKay).
"""
from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path
from random import Random
from struct import iter_unpack, unpack_from

from augment import check
from layer_laws import Law
from local_clock import disk, proper, unlock
from midpoint import prove_laws

UPPER = ((1, 2, 3, 4, 5), (2, 5, 6, 7), (3, 7, 8), (4, 8, 9, 10),
         (5, 10, 11), (6, 11, 12), (7, 12, 13), (8, 13, 14), (9, 14),
         (10, 14, 15), (11, 15, 16), (12, 16), (13, 16), (14, 15, 16),
         (15,), (16,), ())
OLD = tuple(map(int, "02303101212032301"))  # Ignore position zero.
V = range(1, 17)
EDGES = tuple((i, j) for i, row in enumerate(UPPER) for j in row)


def positive():
    g, rim = disk(UPPER, 0)
    d = {v: OLD[v] for v in V}
    check(proper(g, d) and len(EDGES) == 45)
    route, full = unlock(g, rim, d, 0)
    check(len(route) == 3)
    print("shortest repair", route, full)
    return list(map(int, full))


class Shadow(Law):
    def __init__(self, terms, name):
        super().__init__(terms, name)
        x, y = list(range(2, 19)), list(range(19, 36))
        f, h = list(range(36, 40)), list(range(40, 44))

        def distinct(u, v):
            return self.any([self.xor(x[u], x[v]), self.xor(y[u], y[v])])

        def pick(t, a, b):
            return self.any([self.both(-t, a), self.both(t, b)])

        def read(i):
            return pick(y[i], pick(x[i], h[0], h[1]), pick(x[i], h[2], h[3]))

        legal = -self.any(-distinct(u, v) for u, v in EDGES)
        if name == 'keep':
            self.finish([legal, self.any(
                -self.any(distinct(u, v) for u, v in combinations(V, 2) if OLD[u] == OLD[v] == a)
                for a in range(4))])
        else:
            self.finish([legal, self.any(self.xor(f[0], t) for t in f[1:]),
                         -self.any(self.xor(f[OLD[i]], read(i)) for i in V)])


def inspect(blob, cases):
    check([c.n for c in cases] == ['keep', 'common'])
    end = 24 + 32*unpack_from("<Q", blob, 16)[0]
    defs = list(iter_unpack("<4Q", blob[24+32*22:end]))
    root = unpack_from("<QQQ", blob, end)[2]

    def tree(t):
        k = (len(t)+1)//2
        return t[0] if len(t) == 1 else (tree(t[:k]), tree(t[k:]))

    rng = Random(21)
    points = [positive(), list(OLD), [0]*17]
    points.extend([rng.randrange(4) for _ in range(17)] for _ in range(24))
    for q in points:
        for i in range(16):
            f = [i >> j & 1 for j in range(4)]
            h = f if i % 2 == 0 else [rng.randrange(2) for _ in range(4)]
            bits = [x % 2 for x in q] + [x // 2 for x in q] + f + h + [0]*14
            val = {0: tree(bits[:28]), 1: tree(bits[28:]), 8: 1}
            for z, op, a, b in defs:
                if op in (5, 6):
                    check(a == b)
                    val[z] = val[a][op-5]
                elif op == 2:
                    check(a == b)
                    val[z] = 1-val[a]
                else:
                    check(op == 3)
                    val[z] = val[a] & val[b]
            ok = all(q[u] != q[v] for u, v in EDGES)
            keep = any(len({q[v] for v in V if OLD[v] == k}) == 1 for k in range(4))
            common = all(f[OLD[v]] == h[q[v]] for v in V)
            for c, expected in zip(cases, ([ok, keep], [ok, len(set(f)) > 1, common]), strict=True):
                check(expected == [val[c.sym(t)] for t in c.constraints])
            check(val[root] == 1)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    for name in ('micromath', 'curriculum', 'dk', 'output'):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    prove_laws(args.micromath, args.curriculum, args.dk, args.output, 7,
               lambda t: [Shadow(t, 'keep'), Shadow(t, 'common')], inspect,
               lambda cs: cs[0].sym(cs[0].constraints[0]))
