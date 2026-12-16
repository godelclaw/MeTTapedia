"""Finite pentagonal fan laws in the stock Boolean profile.

Take an arbitrary rim, compute its own colour frame, and test the
entire next band in that frame. The pulse case is palette-parametric.
Optionally check the local propagation rule for an arbitrary width.
"""

from argparse import ArgumentParser
from itertools import combinations, product
from pathlib import Path
from struct import iter_unpack, unpack_from

from circuit import TRUE
from hinge_disks import Words
from hinge_return import edges, rim
from midpoint import prove_laws
from readback import require


class Fan(Words):
    def __init__(self, terms, kind):
        self.begin(terms, kind)
        row = self.words
        if kind == "repeat":
            x, y, u, v, w = row
            pre = [(x, y), (u, v), (v, w)]
            pre.extend((s, t) for s in (u, v, w) for t in (x, y))
            self.finish([-self.eq(i, j) for i, j in pre], [self.eq(u, w)])
            return
        if kind == "pulse":
            palette = row[:4]
            pre = list(combinations(palette, 2))
        else:
            i, j, k = (0, 3, 2) if kind == "near" else (4, 2, 1)
            palette = [
                row[i],
                row[j],
                row[k],
                self.plus(row[i], self.plus(row[j], row[k])),
            ]
            pre = list(rim(row)) + [(row[i], row[j]), (row[i], row[k])]
        middle = [palette[i] for i in (2, 0, 3, 0, 1)]
        if kind == "pulse":
            nxt = [palette[i] for i in (3, 2, 1, 2, 0)]
            rows = [middle, nxt]
        else:
            rows = [row, middle] if kind == "near" else [middle, row]
        self.finish(
            [-self.eq(u, v) for u, v in pre],
            [-self.eq(u, v) for u, v in [*combinations(palette, 2), *edges(rows)]],
        )


def inspect(blob, cases):
    end = 24 + 32 * unpack_from("<Q", blob, 16)[0]
    goal = unpack_from("<QQQ", blob, end)[2]
    definitions = list(iter_unpack("<4Q", blob[24 + 32 * 22 : end]))
    defs = {z: (op, x, y) for z, op, x, y in definitions}
    op, pair, right = defs[goal]
    require(op == 3, "conjunction")
    if len(cases) == 4:
        require(defs[right] == (3, cases[2].goal, cases[3].goal), "pulse and repeat")
    else:
        require(right == cases[2].goal, "third law")
    require(defs[pair] == (3, cases[0].goal, cases[1].goal), "fan laws")

    def tree(b):
        return (((b[0], b[1]), b[2]), (b[3], b[4]))

    for bits in product((0, 1), repeat=10):
        val = {0: tree(bits[:5]), 1: tree(bits[5:]), TRUE: 1}
        for z, op, x, y in definitions:
            if op == 3:
                val[z] = val[x] & val[y]
            else:
                require(x == y and op in (2, 5, 6), "unexpected gate")
                val[z] = 1 - val[x] if op == 2 else val[x][op - 5]
        row = [2 * bits[i] + bits[i + 1] for i in range(0, 10, 2)]
        for law, anchors in zip(cases[:3], [(0, 3, 2), (4, 2, 1), None], strict=True):
            if anchors:
                i, j, k = anchors
                p = [row[i], row[j], row[k], row[i] ^ row[j] ^ row[k]]
                pre = [row[t] != row[(t + 1) % 5] for t in range(5)]
                pre.extend([row[i] != row[j], row[i] != row[k]])
            else:
                p = row[:4]
                pre = [a != b for a, b in combinations(p, 2)]
            first = [p[int(i)] for i in "20301"]
            if law.n == "near":
                a, b = row, first
            elif law.n == "far":
                a, b = first, row
            else:
                a, b = first, [p[int(i)] for i in "32120"]
            post = [x != y for x, y in combinations(p, 2)]
            post.extend(r[t] != r[(t + 1) % 5] for r in (a, b) for t in range(5))
            for t in range(5):
                post.extend([b[t] != a[t], b[t] != a[(t + 1) % 5]])
            require([val[x] for x in law.hyp] == pre, "premises")
            require([val[x] for x in law.out] == post, "conclusions")
            require(val[law.goal] == (not all(pre) or all(post)), "implication")
        if len(cases) == 4:
            law = cases[3]
            x, y, u, v, w = row
            pre = [
                x != y,
                u != v,
                v != w,
                u != x,
                u != y,
                v != x,
                v != y,
                w != x,
                w != y,
            ]
            require([val[k] for k in law.hyp] == pre, "repeat premises")
            require([val[k] for k in law.out] == [u == w], "repeat conclusion")
            require(val[law.goal] == (not all(pre) or u == w), "repeat implication")
        require(val[goal] == 1, "joint target")


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        p.add_argument(name, type=lambda s: Path(s).resolve())
    p.add_argument(
        "--wide", action="store_true", help="include the alternating interval law"
    )
    args = p.parse_args()
    kinds = ("near", "far", "pulse") + (("repeat",) if args.wide else ())
    prove_laws(
        args.micromath,
        args.curriculum,
        args.dk,
        args.output,
        4,
        lambda terms: [Fan(terms, k) for k in kinds],
        inspect,
        lambda cases: cases[0].hyp[0],
    )
