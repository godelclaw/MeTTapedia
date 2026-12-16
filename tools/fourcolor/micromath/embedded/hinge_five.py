"""Sharp one-band law for three hinges on a five-column cylinder.

Use four arbitrary tip colours for necessity. For sufficiency use four
arbitrary distinct palette entries. Equality with the successor palette
is ordinary substitution on the shared row.
"""

from argparse import ArgumentParser
from itertools import combinations, product
from pathlib import Path
from struct import iter_unpack, unpack_from

from circuit import TRUE
from hinge_disks import Words
from midpoint import prove_laws
from readback import require


class Band(Words):
    def __init__(self, terms, lower):
        self.begin(terms, "necessary" if lower else "attained")
        a, b, c, d = self.words[:4]
        if lower:
            some = self.any(-self.eq(i, j) for i, j in [(a, b), (b, c), (c, d)])
            self.finish([-self.eq(a, d)], [some])
            return
        top = (a, b, a, c, b)
        bottom = (d, c, d, a, c)
        # 0 -> 3 -> 1 -> 2 -> 0. Check each rim, both caps and all cross edges.
        edges = []
        for i in range(5):
            edges.extend(
                [
                    (top[i], top[i - 1]),
                    (bottom[i], bottom[i - 1]),
                    (top[i], d),
                    (bottom[i], b),
                    (top[i], bottom[i]),
                    (top[i], bottom[i - 1]),
                ]
            )
        required = [-self.eq(u, v) for u, v in edges]
        required.extend(
            [
                -self.eq(top[0], bottom[1]),
                self.eq(bottom[1], top[3]),
                self.eq(top[3], bottom[4]),
            ]
        )
        self.finish(
            [-self.eq(x, y) for x, y in combinations(self.words[:4], 2)], required
        )


def inspect(blob, cases):
    end = 24 + 32 * unpack_from("<Q", blob, 16)[0]
    goal = unpack_from("<QQQ", blob, end)[2]
    definitions = list(iter_unpack("<4Q", blob[24 + 32 * 22 : end]))
    require(definitions[-1] == (goal, 3, cases[0].goal, cases[1].goal), "both laws")
    for bits in product((0, 1), repeat=10):

        def tree(b):
            return (((b[0], b[1]), b[2]), (b[3], b[4]))

        val = {0: tree(bits[:5]), 1: tree(bits[5:]), TRUE: 1}
        for z, op, x, y in definitions:
            if op == 3:
                val[z] = val[x] & val[y]
            else:
                require(x == y and op in (2, 5, 6), "unexpected gate")
                val[z] = 1 - val[x] if op == 2 else val[x][op - 5]
        a, b, _c, d = palette = [2 * bits[i] + bits[i + 1] for i in range(0, 8, 2)]
        top, bottom = ([palette[int(i)] for i in row] for row in ("01021", "32302"))
        conclusions = []
        for i in range(5):
            u, v = top[i], bottom[i]
            conclusions.extend(
                [
                    u != top[i - 1],
                    v != bottom[i - 1],
                    u != d,
                    v != b,
                    u != v,
                    u != bottom[i - 1],
                ]
            )
        path = [top[0], bottom[1], top[3], bottom[4]]
        conclusions.extend([path[0] != path[1], path[1] == path[2], path[2] == path[3]])
        for law, pre, post in [
            (cases[0], [a != d], [len(set(palette)) > 1]),
            (cases[1], [i != j for i, j in combinations(palette, 2)], conclusions),
        ]:
            require([val[i] for i in law.hyp] == pre, "premises")
            require([val[i] for i in law.out] == post, "conclusions")
            require(
                val[law.bad] == (all(pre) and not all(post)) and val[law.goal] == 1,
                "law",
            )
        require(val[goal] == 1, "conjunction")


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
        4,
        lambda terms: [Band(terms, lower) for lower in (True, False)],
        inspect,
        lambda cases: cases[0].hyp[0],
    )
