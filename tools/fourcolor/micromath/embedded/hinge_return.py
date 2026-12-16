"""Finite local content of the five-column fixed-exterior reduction.

One challenge conjoins normalization, all four return templates and
the obstructed four-band boundary. Each input bit is a projection.
"""

from argparse import ArgumentParser
from itertools import combinations, pairwise, product
from pathlib import Path
from struct import iter_unpack, unpack_from

from circuit import TRUE
from hinge_disks import Words
from midpoint import prove_laws
from readback import require

LOOPS = {
    5: ("32302", "10230", "31012", "23230"),
    6: ("32302", "10210", "21323", "30101", "23230"),
    7: ("32302", "01231", "23103", "12320", "31012", "23230"),
}


def rim(a):
    for i in range(5):
        yield a[i], a[(i + 1) % 5]


def edges(path):
    for a in path:
        yield from rim(a)
    for a, b in pairwise(path):
        for i in range(5):
            yield a[i], b[i]
            yield a[(i + 1) % 5], b[i]


def templates(colours):
    def row(s):
        return [colours[int(i)] for i in s]

    for root in ("01021", "01023"):
        rows = [root]
        for _ in range(4):
            rows.append(rows[-1].translate(str.maketrans("0123", "3201")))
        require(rows[0] == rows[-1], "palette drift")
        yield list(map(row, rows))
        for n, middle in LOOPS.items():
            require(len(middle) == n - 1, "length")
            yield list(map(row, [root, *middle, root]))


class Reduction(Words):
    def __init__(self, terms, kind):
        self.begin(terms, kind)
        if kind == "normalize":
            a = self.words[:5]
            options = []
            for j in range(5):
                x, y, u, z, w = a[j:] + a[:j]
                spare = self.plus(self.plus(x, y), z)
                fits = self.any([self.eq(w, y), self.eq(w, spare)])
                options.append(
                    self.both(self.eq(x, u), self.both(-self.eq(y, z), fits))
                )
            self.finish([-self.eq(i, j) for i, j in rim(a)], [self.any(options)])
        elif kind == "insert":
            palette = self.words[:4]
            paths = list(templates(palette))
            self.paths = [
                [[tuple(self.sym(t) for t in entry) for entry in row] for row in path]
                for path in paths
            ]

            # Keep each band's complete ordered incidence. Equal tests still share gates.
            def all_edges(tests):
                if len(tests) == 1:
                    return tests[0]
                mid = (len(tests) + 1) // 2
                return self.both(all_edges(tests[:mid]), all_edges(tests[mid:]))

            self.finish(
                [-self.eq(i, j) for i, j in combinations(palette, 2)],
                [all_edges([-self.eq(i, j) for i, j in edges(path)]) for path in paths],
            )
        else:

            def fixed(s):
                return [tuple(1 if int(c) & mask else -1 for mask in (2, 1)) for c in s]

            path = [
                fixed("01012"),
                self.words[:5],
                self.words[5:10],
                self.words[10:15],
                fixed("23203"),
            ]
            checks = [-self.eq(i, j) for i, j in edges(path)]
            self.finish(checks[:-1], [-checks[-1]])


def inspect(blob, cases):
    end = 24 + 32 * unpack_from("<Q", blob, 16)[0]
    goal = unpack_from("<QQQ", blob, end)[2]
    definitions = list(iter_unpack("<4Q", blob[24 + 32 * 22 : end]))
    defs = {z: (op, x, y) for z, op, x, y in definitions}

    def meet(node, items):
        if len(items) == 1:
            require(node == items[0], "operand")
            return
        op, x, y = defs[node]
        require(op == 3, "conjunction")
        m = (len(items) + 1) // 2
        meet(x, items[:m])
        meet(y, items[m:])

    meet(goal, [law.goal for law in cases])
    for law in cases:
        require(defs[law.goal] == (2, law.bad, law.bad), "negation")
        meet(law.bad, law.hyp + [law.sym(law.constraints[-1])])

    def tree(bits):
        if len(bits) == 1:
            return bits[0]
        m = (len(bits) + 1) // 2
        return tree(bits[:m]), tree(bits[m:])

    norm, ins, block = cases
    for a in product(range(4), repeat=5):
        colours = list(a) + list(a[1:] + a[:1]) + list(reversed(a))
        bits = [k for v in colours for k in (v >> 1, v & 1)] + [0] * 5
        val = {0: tree(bits[:18]), 1: tree(bits[18:]), TRUE: 1}
        for z, op, x, y in definitions:
            if op == 3:
                val[z] = val[x] & val[y]
            elif op == 2:
                require(x == y, "negation")
                val[z] = 1 - val[x]
            else:
                require(op in (5, 6) and x == y, "projection")
                val[z] = val[x][op - 5]
        for law in cases:
            require(val[law.goal] == 1 and not val[law.bad], "law")
            require(
                val[law.sym(law.constraints[-1])] == (not all(val[x] for x in law.out)),
                "postcondition",
            )
        require([val[x] for x in norm.hyp] == [i != j for i, j in rim(a)], "rim")
        forms = []
        for j in range(5):
            x, y, u, z, w = a[j:] + a[:j]
            forms.append(x == u and y != z and w in (y, x ^ y ^ z))
        require(val[norm.out[0]] == any(forms), "normal form")
        paths = [
            [[2 * val[x] + val[y] for x, y in row] for row in path]
            for path in ins.paths
        ]
        require(paths == list(templates(a[:4])), "template wiring")
        require(
            [val[x] for x in ins.hyp] == [i != j for i, j in combinations(a[:4], 2)],
            "palette",
        )
        require(
            [val[x] for x in ins.out]
            == [all(i != j for i, j in edges(path)) for path in paths],
            "return contacts",
        )
        rows = [
            [0, 1, 0, 1, 2],
            colours[:5],
            colours[5:10],
            colours[10:15],
            [2, 3, 2, 0, 3],
        ]
        tests = [i != j for i, j in edges(rows)]
        require(
            [val[x] for x in block.hyp] == tests[:-1]
            and val[block.out[0]] != tests[-1],
            "obstruction",
        )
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
        6,
        lambda terms: [Reduction(terms, k) for k in ("normalize", "insert", "sharp")],
        inspect,
        lambda cases: cases[0].hyp[0],
    )
