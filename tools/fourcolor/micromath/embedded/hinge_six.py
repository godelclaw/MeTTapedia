"""One row between two hexagons closed by inscribed triangles.

The near disk sees the word 102102, the far disk sees 210210.
The same palette cycle advances the middle row at every height.
"""

from argparse import ArgumentParser
from itertools import product
from pathlib import Path
from struct import iter_unpack, unpack_from

from circuit import TRUE
from hinge_disks import Words
from midpoint import prove_laws
from readback import require


def band(a, b):
    for i in range(6):
        j = (i + 1) % 6
        yield a[i], a[j]
        yield b[i], b[j]
        yield b[i], a[i]
        yield b[i], a[j]


class Inscribed(Words):
    def __init__(self, terms, pulse):
        self.begin(terms, "advance" if pulse else "ends")
        row = self.words[:6]
        a, b, c = row[::2]
        pre = [(a, b), (a, c), (b, c)]
        first = [b, a, c] * 2
        second = [c, b, a] * 2
        if pulse:
            post = list(band(first, second))
        else:
            pre.extend(zip(row, row[1:] + row[:1], strict=True))
            post = [*band(row, first), *band(second, row)]
        self.finish([-self.eq(*p) for p in pre], [-self.eq(*p) for p in post])


def inspect(blob, cases):
    end = 24 + 32 * unpack_from("<Q", blob, 16)[0]
    goal = unpack_from("<QQQ", blob, end)[2]
    definitions = list(iter_unpack("<4Q", blob[24 + 32 * 22 : end]))
    defs = {z: (op, x, y) for z, op, x, y in definitions}
    ends, pulse = cases
    require(defs[goal] == (3, ends.goal, pulse.goal), "two laws")

    def tree(bits):
        if len(bits) == 1:
            return bits[0]
        m = (len(bits) + 1) // 2
        return tree(bits[:m]), tree(bits[m:])

    def check(a, b):
        return [
            test
            for i in range(6)
            for test in (
                a[i] != a[(i + 1) % 6],
                b[i] != b[(i + 1) % 6],
                b[i] != a[i],
                b[i] != a[(i + 1) % 6],
            )
        ]

    # The balanced input tree uses the first 12 of 20 leaves. Track all
    # leaves structurally, so the semantic tests may fix the padding.
    paths = {0: list(range(10)), 1: list(range(10, 20))}
    for z, op, x, y in definitions:
        if op in (5, 6):
            require(x == y and x in paths, "projection")
            group = paths[x]
            m = (len(group) + 1) // 2
            paths[z] = group[:m] if op == 5 else group[m:]
            require(paths[z], "nonempty group")
        else:
            for k in (x, y):
                if k in paths:
                    require(len(paths[k]) == 1 and paths[k][0] < 12, "padding")
    for row in product(range(4), repeat=6):
        bits = [k for v in row for k in (v >> 1, v & 1)] + [0] * 8
        val = {0: tree(bits[:10]), 1: tree(bits[10:]), TRUE: 1}
        for z, op, x, y in definitions:
            if op == 3:
                val[z] = val[x] & val[y]
            elif op == 2:
                require(x == y, "negation")
                val[z] = 1 - val[x]
            else:
                require(x == y and op in (5, 6), "projection")
                val[z] = val[x][op - 5]
        tri = [row[0] != row[2], row[0] != row[4], row[2] != row[4]]
        rim = [row[i] != row[(i + 1) % 6] for i in range(6)]
        a = [row[int(i)] for i in "204204"]
        b = [row[int(i)] for i in "420420"]
        for law, pre, post in (
            (ends, tri + rim, check(row, a) + check(b, row)),
            (pulse, tri, check(a, b)),
        ):
            require([val[k] for k in law.hyp] == pre, "premises")
            require([val[k] for k in law.out] == post, "conclusions")
            require(val[law.goal] == (not all(pre) or all(post)), "implication")
        require(val[goal] == 1, "joint target")


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        p.add_argument(name, type=lambda s: Path(s).resolve())
    args = p.parse_args()
    prove_laws(
        args.micromath,
        args.curriculum,
        args.dk,
        args.output,
        5,
        lambda terms: [Inscribed(terms, flag) for flag in (False, True)],
        inspect,
        lambda cases: cases[0].hyp[0],
    )
