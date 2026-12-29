"""One palette test for all sixteen faces between two eight-cycles.

Read the vertices in alternating order. Distance two follows a row,
distance one crosses rows. The three partitions of four colours into
pairs are given by the two coordinate bits and their parity.
"""
from argparse import ArgumentParser
from itertools import product
from pathlib import Path
from struct import iter_unpack, unpack_from

from circuit import AND, FALSE, LEFT, NOT, RIGHT, TRUE
from layer_laws import Law
from paired_path import prove_chain
from readback import require


class Face(Law):
    def __init__(self, terms, k):
        super().__init__(terms, f"face{k}")
        self.args = []
        rows = []
        for j in range(k, k+3):
            a = 2+2*(j % 16)
            self.args.extend((self.sym(a), self.sym(a+1)))
            rows.append((a, a+1, self.xor(a, a+1)))

        def unequal(x, y):
            return self.any(self.xor(x[t], y[t]) for t in (0, 1))

        edges = [unequal(x, y) for x, y in zip(rows, rows[1:] + rows[:1], strict=True)]
        splits = [self.any((self.xor(x, y), self.xor(y, z)))
                  for x, y, z in zip(*rows, strict=True)]
        proper = -self.any(-e for e in edges)
        separated = -self.any(-s for s in splits)
        self.tests = [self.sym(t) for t in (*edges, *splits, proper, separated)]
        self.finish([self.any([proper, separated]), -self.both(proper, separated)])
        self.broken = terms.neg(self.goal)


def inspect(raw, cases):
    """Check the exact joint wiring and exhaust each face in its own six variables."""
    base = cases[0].terms.base
    end, size = unpack_from("<QQ", raw, 8)
    mark = 24+32*size
    require(raw[:8] == b"MiMATH\0\4" and raw[24:24+len(base)] == base, "foundation")
    require(end == size-4, "signature")
    truth, false, goal = unpack_from("<QQQ", raw, mark)
    require((truth, false) == (TRUE, FALSE), "roles")
    defs, names = {}, {}
    for k, (t, op, x, y) in enumerate(iter_unpack("<4Q", raw[24+len(base):mark]), 19):
        require(t == k and max(x, y) < t, "definition order")
        names[op, x, y] = t
        defs[t] = op, x, y

    def leaves(root, n):
        if n == 1:
            return [root]
        return (leaves(names[LEFT, root, root], (n+1)//2)
                + leaves(names[RIGHT, root, root], n//2))

    inputs = leaves(0, 18) + leaves(1, 17)
    require(len(set(inputs)) == len(inputs), "independent projections")
    vertices = [inputs[i:i+2] for i in range(0, 32, 2)]

    def split(t, n):
        if n == 1:
            return [t]
        op, x, y = defs[t]
        require(op == AND, "joint goal")
        return split(x, (n+1)//2) + split(y, n//2)

    def meet(x, y):
        return names[AND, x, y]

    def neg(x):
        return names[NOT, x, x]

    def iff(x, y):
        return neg(meet(neg(meet(neg(x), neg(y))), neg(meet(x, y))))

    require(len(cases) == 16 and len({c.goal for c in cases}) == 16, "sixteen faces")
    require(split(goal, 16) == [c.goal for c in cases], "goals")
    # Each row edge has exactly one tip, on the other row, including at the seam.
    for i, case in enumerate(cases):
        a, b, c = (vertices[j % 16] for j in range(i, i+3))
        require(case.args == a+b+c, "shared colours")
        require(case.args[2:] == cases[(i+1) % 16].args[:4], "wrap")
        e, f, g, u, v, w, proper, separated = case.tests
        require(proper == meet(meet(e, f), g), "all edges")
        require(separated == meet(meet(u, v), w), "all splits")
        require(case.goal == iff(proper, separated), "predicate wiring")
        for r, s, t in product(range(4), repeat=3):
            cache = {TRUE: True, FALSE: False}
            for offset, colour in zip((0, 2, 4), (r, s, t), strict=True):
                for bit in (0, 1):
                    cache[case.args[offset+bit]] = bool(colour & (1 << bit))

            def value(idx):
                if idx not in cache:
                    op, u, v = defs[idx]
                    require(op == AND or (op == NOT and u == v), "face support")
                    x, y = value(u), value(v)
                    cache[idx] = x and y if op == AND else not x
                return cache[idx]

            edges = [r != s, s != t, t != r]
            splits = [0 < sum(z in pair for z in (r, s, t)) < 3
                      for pair in ((0, 2), (0, 1), (0, 3))]
            require(list(map(value, case.tests)) == edges+splits+[all(edges), all(splits)],
                    "edge and palette observations")
            require(value(case.goal) and not value(case.broken), "equivalence")
            if all(edges):
                for pair in ((0, 1), (0, 2), (0, 3)):
                    if (r in pair) == (t in pair):
                        require((r in pair) != (s in pair), "transfer across rows")
    print("16 faces, 64 assignments per face, 3 splits, shared wrap in both directions")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    prove_chain(args.micromath, args.curriculum, args.dk, args.output, Face, 16, 6, inspect,
                capacity=6)
