"""Prove the two pointwise graph maps for actual Micromath disks.

Read the vertices, rings, marked edges and darts from the stock producer.
The chart is a proposed correspondence. Check it before building any gates.
"""

import os
import runpy
from argparse import ArgumentParser
from functools import reduce
from hashlib import sha256
from itertools import combinations, permutations
from pathlib import Path
from struct import iter_unpack, unpack_from

from circuit import TRUE, Order
from midpoint import prove_laws
from readback import require

# Small, large, removed edge and third corner, new vertex, map of retained vertices.
CHARTS = [
    (27, 35, (5, 7, 4), 10, [0, 1, 2, 4, 3, 5, 6, 9, 7, 8, 11, 12, 13, 14, 15]),
    (
        11,
        15,
        (10, 7, 6),
        16,
        [1, 0, 2, 3, 7, 6, 5, 4, 8, 9, 15, 17, 12, 14, 10, 13, 11],
    ),
    (
        29,
        40,
        (10, 4, 5),
        17,
        [0, 6, 7, 5, 4, 1, 2, 8, 3, 9, 15, 16, 10, 11, 12, 13, 14],
    ),
    (20, 23, (11, 12, 3), 14, [1, 2, 3, 0, *range(4, 12), 13, 12, *range(15, 21)]),
]


def consecutive(row):
    return list(zip(row, row[1:] + row[:1]))


def read(um):
    root = um / "build/four-color/reference/configurations.v"
    require(
        sha256(root.read_bytes()).hexdigest()
        == "4842e9bdd94a2f8054e5c8002094eea099393051a984dd2fb755808f29c85fca",
        "catalogue",
    )
    os.environ["UM4CT_PYTHON_HOST_PREPARE"] = "1"
    ref = runpy.run_path(str(um / "prover/four-color/experiment/structure-data.py"))
    catalog = {
        int(name[2:]): (prog, marks)
        for name, prog, marks in ref["inputs"].read_catalog(root)
    }
    disks = {}
    for pair in CHARTS:
        for index in pair[:2]:
            g = ref["maps"].configuration(*catalog[index], with_map=True)
            ref["audit"](g["dart_map"])
            disks[index] = g
    return disks


def oriented_triangles(graph):
    """Read the actual node cycles in the dual map with the ring facing out."""
    darts = graph["dart_map"]

    def cycles(p):
        seen = set()
        for i in range(len(p)):
            if i in seen:
                continue
            cycle = []
            while i not in seen:
                seen.add(i)
                cycle.append(i)
                i = p[i]
            require(i == cycle[0], "permutation")
            yield cycle

    labels = {x: v for v, orbit in enumerate(cycles(darts["face"])) for x in orbit}
    require(
        {tuple(sorted((labels[x], labels[y]))) for x, y in enumerate(darts["edge"])}
        == set(graph["edges"]),
        "dart adjacency",
    )
    require(
        {
            tuple(sorted((labels[x], labels[darts["edge"][x]])))
            for x in darts["contract"]
        }
        == set(graph["contract"]),
        "dart contractions",
    )
    faces = [[labels[x] for x in orbit] for orbit in cycles(darts["node"])]
    ring = graph["ring"]
    (outer,) = [t for t in faces if len(t) != 3]
    i = outer.index(ring[0])
    outer = outer[i:] + outer[:i]
    if outer == ring:
        faces = [t[::-1] for t in faces]
    else:
        require([outer[0]] + outer[:0:-1] == ring, "ring orientation")
    return [t for t in faces if len(t) == 3]


def orientation(g, h, f, a, b, c, z, reverse):
    """One global reflection is allowed. No individual triangle may be reversed."""

    def canon(t):
        return min(tuple(t[i:] + t[:i]) for i in range(3))

    old = [canon(row) for row in oriented_triangles(g)]
    old.remove(canon([a, b, c]))
    expected = [canon([f[v] for v in row]) for row in old]
    expected.extend([canon([f[a], z, f[c]]), canon([z, f[b], f[c]])])
    actual = [canon(row[::-1] if reverse else row) for row in oriented_triangles(h)]
    require(sorted(actual) == sorted(expected), "oriented face image")


def align(disks, chart):
    lo, hi, (a, b, c), z, f = chart
    g, h = disks[lo], disks[hi]
    require(
        len(f) == g["vertices"] and sorted(f + [z]) == list(range(h["vertices"])),
        "vertices",
    )
    edge = lambda x, y: (min(x, y), max(x, y))
    old = set(g["edges"])
    require(
        {edge(a, b), edge(a, c), edge(b, c)} <= old and c not in g["ring"], "triangle"
    )
    old.remove(edge(a, b))
    require(
        {edge(f[i], f[j]) for i, j in old} | {edge(z, f[i]) for i in (a, b, c)}
        == set(h["edges"]),
        "edge image",
    )
    require(
        edge(a, b) not in g["contract"]
        and {edge(f[i], f[j]) for i, j in g["contract"]} == set(h["contract"]),
        "marks",
    )
    r = g["ring"]
    r = r[r.index(a) :] + r[: r.index(a)]
    require(r[1] == b, "direction")
    s = [f[a], z] + [f[i] for i in r[1:]]
    t = h["ring"]
    t = t[t.index(s[0]) :] + t[: t.index(s[0])]
    require(t == s or [t[0]] + t[:0:-1] == s, "ring image")
    for graph, ring in [(g, r), (h, s)]:
        require(
            all(
                edge(i, j) in graph["edges"] and edge(i, j) not in graph["contract"]
                for i, j in consecutive(ring)
            ),
            "ring validity",
        )
    orientation(g, h, f, a, b, c, z, t != s)
    return r, s


class Words(Order):
    def begin(self, terms, name):
        self.terms, self.n = terms, name
        self.symbols = [None, TRUE, *terms.inputs.values()]
        self.gates = {}
        self.words = [(i, i + 1) for i in range(2, len(self.symbols), 2)]

    def xor(self, a, b):
        return self.both(self.any([a, b]), -self.both(a, b))

    def plus(self, x, y):
        return tuple(self.xor(a, b) for a, b in zip(x, y, strict=True))

    def eq(self, x, y):
        return -self.any(self.plus(x, y))

    def pick(self, bit, x, y):
        return tuple(
            self.any([self.both(bit, a), self.both(-bit, b)])
            for a, b in zip(x, y, strict=True)
        )

    def finish(self, hypotheses, conclusions):
        self.hyp = [self.sym(k) for k in hypotheses]
        self.out = [self.sym(k) for k in conclusions]
        self.constraints = hypotheses + [self.any(-k for k in conclusions)]
        self.bad = self.terms.conjoin([self.sym(k) for k in self.constraints])
        self.goal = self.terms.neg(self.bad)


class Disk(Words):
    def __init__(self, terms, disks, chart, lift):
        lo, hi, (a, b, c), z, f = chart
        self.begin(terms, f"d{hi}_{lo}_" + ("lift" if lift else "return"))
        self.g, self.h, self.chart, self.lift = disks[lo], disks[hi], chart, lift
        r, s = self.rings = align(disks, chart)
        if lift:
            lower = self.words[: len(f)]
            upper = [None] * (len(f) + 1)
            for i, j in enumerate(f):
                upper[j] = lower[i]
            colour = (1, 1)
            for candidate in [(1, -1), (-1, 1), (-1, -1)]:
                used = self.any(self.eq(candidate, lower[i]) for i in (a, b, c))
                colour = self.pick(used, colour, candidate)
            upper[z] = colour
        else:
            upper = self.words[: len(f) + 1]
            lower = [upper[j] for j in f]

        def edges(graph, field):
            signs = [
                self.eq(field[i], field[j])
                if lift and (i, j) in graph["contract"]
                else -self.eq(field[i], field[j])
                for i, j in graph["edges"]
            ]
            return signs

        def trace(ring, field):
            return [self.plus(field[i], field[j]) for i, j in consecutive(ring)]

        self.fields = [lower, upper]
        u, v = trace(r, lower), trace(s, upper)
        self.traces = [u, v]
        old, new = edges(self.g, lower), edges(self.h, upper)
        inputs, outputs = (old, new) if lift else (new, old)
        distinct = -self.eq(v[0], v[1])
        if not lift:
            inputs.append(distinct)
        # Both words are nonzero and closed. Keep one ordered suffix.
        outputs.extend([distinct, self.eq(self.plus(v[0], v[1]), u[0])])
        outputs.extend(self.eq(x, y) for x, y in zip(u[1:], v[2:], strict=True))
        for word in (u, v):
            outputs.extend(self.any(x) for x in word)
            outputs.append(-self.any(reduce(self.plus, word)))
        self.finish(inputs, outputs)


class Palette(Words):
    def __init__(self, terms):
        self.begin(terms, "palette")
        perm = self.words[:4]

        def rename(x):
            i, j = x
            return self.pick(
                i, self.pick(j, perm[3], perm[2]), self.pick(j, perm[1], perm[0])
            )

        def linear(x):
            return self.plus(perm[0], rename(x))

        a, b = self.words[4:6]
        self.finish(
            [-self.eq(x, y) for x, y in combinations(perm, 2)],
            [
                self.eq(self.plus(rename(a), rename(b)), linear(self.plus(a, b))),
                self.eq(self.plus(linear(a), linear(b)), linear(self.plus(a, b))),
                -self.xor(self.eq(a, b), self.eq(linear(a), linear(b))),
                -self.xor(self.any(a), self.any(linear(a))),
            ],
        )


def inspect(blob, cases):
    """Check the top-level syntax and both graph interpretations independently."""
    end = 24 + 32 * unpack_from("<Q", blob, 16)[0]
    goal = unpack_from("<QQQ", blob, end)[2]
    definitions = list(iter_unpack("<4Q", blob[24 + 32 * 22 : end]))
    by_id = {z: (op, x, y) for z, op, x, y in definitions}

    def meet(node, leaves):
        if len(leaves) == 1:
            require(node == leaves[0], "wrong operand")
            return
        op, x, y = by_id[node]
        require(op == 3, "missing conjunction")
        k = (len(leaves) + 1) // 2
        meet(x, leaves[:k])
        meet(y, leaves[k:])

    meet(goal, [law.goal for law in cases])
    for law in cases:
        require(by_id[law.goal] == (2, law.bad, law.bad), "wrong implication")
        meet(law.bad, law.hyp + [law.sym(law.constraints[-1])])

    def tree(bits):
        if len(bits) == 1:
            return bits[0]
        m = (len(bits) + 1) // 2
        return tree(bits[:m]), tree(bits[m:])

    # The readback checks wiring. Universality comes from the two proof checkers.
    for seed, perm in enumerate(permutations(range(4))):
        values = list(perm) + [(i * i + seed * i + seed // 4) % 4 for i in range(24)]
        bits = [x for t in values for x in (t >> 1, t & 1)]
        val = {0: tree(bits[:28]), 1: tree(bits[28:]), TRUE: 1}
        for z, op, x, y in definitions:
            if op in (5, 6):
                require(x == y, "projection")
                val[z] = val[x][op - 5]
            elif op == 2:
                require(x == y, "negation")
                val[z] = 1 - val[x]
            else:
                require(op == 3, "unexpected op")
                val[z] = val[x] & val[y]
        for law in cases:
            require(val[law.goal] == 1 and val[law.bad] == 0, "wrong target")
            require(
                val[law.sym(law.constraints[-1])] == (not all(val[x] for x in law.out)),
                "wrong failure predicate",
            )
            if isinstance(law, Palette):
                require(all(val[x] for x in law.hyp + law.out), "palette")
                continue
            _, _, (a, b, c), z, f = law.chart
            if law.lift:
                low = values[: len(f)]
                high = [0] * (len(f) + 1)
                for i, j in enumerate(f):
                    high[j] = low[i]
                high[z] = min(set(range(4)) - {low[a], low[b], low[c]})
            else:
                high = values[: len(f) + 1]
                low = [high[j] for j in f]

            def read(field, val=val, law=law):
                return [val[law.sym(x)] * 2 + val[law.sym(y)] for x, y in field]

            check_edges, traces = [], []
            for j, (g, field) in enumerate(((law.g, low), (law.h, high))):
                require(read(law.fields[j]) == field, "vertex correspondence")
                traces.append(
                    [field[u] ^ field[v] for u, v in consecutive(law.rings[j])]
                )
                require(read(law.traces[j]) == traces[j], "trace mismatch")
                check_edges.append(
                    [
                        (field[u] == field[v]) == (law.lift and (u, v) in g["contract"])
                        for u, v in g["edges"]
                    ]
                )
            u, v = traces
            premise, result = check_edges if law.lift else check_edges[::-1]
            distinct = v[0] != v[1]
            if not law.lift:
                premise.append(distinct)
            result += [distinct, (v[0] ^ v[1]) == u[0]]
            result += [x == y for x, y in zip(u[1:], v[2:], strict=True)]
            for trace in traces:
                result += list(map(bool, trace)) + [reduce(int.__xor__, trace) == 0]
            require([val[x] for x in law.hyp] == premise, "edge premise")
            require([val[x] for x in law.out] == result, "edge conclusion")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    parser.add_argument("--pairs", type=int, choices=(1, 3, 4), default=4)
    args = parser.parse_args()
    disks = read(args.micromath)

    def laws(terms):
        return [Palette(terms)] + [
            Disk(terms, disks, chart, up)
            for chart in CHARTS[: args.pairs]
            for up in (True, False)
        ]

    prove_laws(
        args.micromath,
        args.curriculum,
        args.dk,
        args.output,
        7,
        laws,
        inspect,
        lambda cases: cases[1].hyp[0],
    )
