"""One defective field on a triangulated disk and two repairs on its closure.

The positive part allows all renamings of the four colours. Each
vertex has three candidate colours, represented by three independent
Booleans. Any nonempty subsets satisfying edge disjointness would give
a colouring by choosing one candidate per vertex.
"""

from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path
from struct import iter_unpack, unpack_from

from circuit import AND, FALSE, LEFT, NOT, RIGHT, TRUE
from layer_laws import Law
from midpoint import prove_laws
from port_laws import measure
from port_surface import sphere
from readback import require

# Seven digits add a new ring. Two digits replace the indicated
# vertex of the rim, joining the new vertex to it and both neighbours.
SEED = ("1123132", "2312013", "52", "00", "61", "53", "1203103",
        "13", "52", "00", "1210312", "32", "60", "13", "0201023")
LID = "3132312"


def construct(close):
    p, rim, edges = [0], [0]*7, set()

    def attach(c, neighbours):
        v = len(p)
        edges.update((i, v) for i in neighbours)
        p.append(c)
        return v

    for word in SEED + ((LID,) if close else ()):
        if len(word) == 2:
            k, c = map(int, word)
            rim[k] = attach(c, [rim[k-1], rim[k], rim[(k+1)%7]])
        else:
            rim = [attach(int(word[i]), [rim[i], rim[(i+1)%7]]) for i in range(7)]
            edges.update((min(i, j), max(i, j)) for i, j in zip(rim, rim[1:] + rim[:1]))
    if close:
        attach(0, rim)
    require([(i, j) for i, j in edges if p[i] == p[j]] == [(1, 2)], "initial defect")
    return p, sorted(edges)


def palettes(p):
    return [(v, c) for v, old in enumerate(p) for c in range(4) if c != old]


class Disk(Law):
    def __init__(self, terms):
        super().__init__(terms, "disk")
        p, edges = construct(False)
        wires = {pair: j for j, pair in enumerate(palettes(p), 2)}
        required = [self.any(wires[i, c] for c in range(4) if (i, c) in wires)
                    for i in range(len(p))]
        conflicts = [-self.both(wires[i, c], wires[j, c]) for i, j in edges
                     for c in range(4) if (i, c) in wires and (j, c) in wires]
        self.finish(required + conflicts)
        self.broken = terms.neg(self.goal)


FIXED = tuple(map(int, "310120203203132013203120122310303203112312313220102013"))
FREE = tuple(map(int, "203013032120121003230120122310303203112312313220102013"))


def turn(p):
    return [c ^ 2 if j in (8, 16) else c for j, c in enumerate(p)]


class Rescue(Law):
    """Check the two full fields with symbolic colour names."""

    def __init__(self, terms):
        super().__init__(terms, "rescue")
        p, edges = construct(True)
        q = turn(p)
        palette = [(i, i+1) for i in range(2, 10, 2)]

        def apart(i, j):
            return self.any(self.xor(a, b) for a, b in zip(palette[i], palette[j], strict=True))

        guard = -self.any(-apart(i, j) for i, j in combinations(range(4), 2))
        tests = []
        for field in (p, q, FIXED, FREE):
            for i, j in edges:
                v = apart(field[i], field[j])
                tests.append(-v if (field is p or field is q) and (i, j) == (1, 2) else v)
        for i in range(54):
            v = apart(p[i], FIXED[i])
            tests.extend((-v if i == 1 else v, apart(q[i], FREE[i])))
        self.observed = list(map(self.sym, tests))
        self.antecedent = self.sym(guard)
        # Keep the conjunction shallow. Each leaf checks a specified edge
        # or a specified comparison of the two assignments at one vertex.
        def meet(checks):
            if len(checks) == 1:
                return checks[0]
            m = (len(checks)+1)//2
            return self.both(meet(checks[:m]), meet(checks[m:]))

        self.finish([guard, -meet(tests)])


def inspect(raw, cases):
    """Read the actual projection trees and clauses back from the challenge."""
    require(len(cases) == 2, "disk and closure")
    source = cases[0].terms.base
    end, size = unpack_from("<QQ", raw, 8)
    mark = 24 + 32*size
    require(raw[:8] == b"MiMATH\0\4" and raw[24:24+len(source)] == source, "foundation")
    require((end, size) == (size-4, size), "signature")
    truth, false, goal = unpack_from("<QQQ", raw, mark)
    require((truth, false) == (TRUE, FALSE), "roles")
    defs, names = {}, {}
    for k, (t, op, x, y) in enumerate(iter_unpack("<4Q", raw[24+len(source):mark]), 19):
        require(t == k and max(x, y) < t, "definition order")
        require(op == AND or (op in (LEFT, RIGHT, NOT) and x == y), "primitive")
        defs[t], names[op, x, y] = (op, x, y), t

    def position(k):
        count, root = 165, None
        while count > 1:
            half = (count+1)//2
            right = int(k >= half)
            root = right if root is None else names[LEFT+right, root, root]
            if right:
                k -= half
            count = count-half if right else half
        return root

    def split(t, op=AND):
        tag, x, y = defs[t]
        require(tag == op, "operator")
        return x, y

    def complement(t):
        return split(t, NOT)[0]

    def leaves(t):
        tag, x, y = defs[t]
        if tag == AND:
            yield from leaves(x)
            yield from leaves(y)
        else:
            yield complement(t)

    p, edges = construct(False)
    slots = {position(k): item for k, item in enumerate(palettes(p))}
    require(len(slots) == 3*46, "independent choices")
    disk, rescue = split(goal)
    rows = list(leaves(complement(disk)))
    for i, row in enumerate(rows[:46]):
        t, z = split(row)
        cols = [slots[complement(u)] for u in (*split(t), z)]
        require(all(v == i for v, _ in cols) and {c for _, c in cols} == set(range(4))-{p[i]},
                "full domain")
    arcs = [tuple(slots[t] for t in split(row)) for row in rows[46:]]
    target = {((i, c), (j, c)) for i, j in edges for c in set(range(4))-{p[i], p[j]}}
    require(set(arcs) == target and len(arcs) == len(target), "exact edge exclusions")
    print(len(edges), "disk edges,", len(rows), "constraints,", len(slots), "choice bits")

    p, edges = construct(True)
    sphere(len(p), edges)
    q = turn(p)
    chain = {8}
    while True:
        extra = {v for i, j in edges if p[i] ^ p[j] == 2 and (i in chain or j in chain)
                 for v in (i, j)} - chain
        if not extra:
            break
        chain.update(extra)
    require(chain == {8, 16}, "whole component")
    check = cases[1]
    guard, bad = split(complement(rescue))
    require(guard == check.antecedent and len(check.observed) == 4*156+2*54, "field tests")

    def meet(bits):
        if len(bits) == 1:
            return bits[0]
        m = (len(bits)+1)//2
        a, b = meet(bits[:m]), meet(bits[m:])
        if b == TRUE or a == b:
            return a
        if a == TRUE:
            return b
        return names[AND, a, b]

    require(complement(bad) == meet(check.observed), "all comparisons in the conclusion")
    for code in range(256):
        state = {TRUE: True, FALSE: False}
        state.update((position(i), bool(code & (1 << i))) for i in range(8))
        for t, (op, x, y) in defs.items():
            if op == AND and x in state and y in state:
                state[t] = state[x] and state[y]
            if op == NOT and x in state:
                state[t] = not state[x]
        names4 = [(code >> (2*i)) & 3 for i in range(4)]
        require(state[guard] == (len(set(names4)) == 4), "distinct names")
        a, b, keep, move = [[names4[j] for j in word] for word in (p, q, FIXED, FREE)]
        wanted = []
        for k, field in enumerate((a, b, keep, move)):
            for i, j in edges:
                wanted.append((field[i] == field[j]) == (k < 2 and i == 1 and j == 2))
        for i in range(54):
            wanted += [(a[i] == keep[i]) == (i == 1), b[i] != move[i]]
        require([state[t] for t in check.observed] == wanted, "complete restoration")
        require(state[rescue] and (not state[guard] or all(wanted)), "implication")
    print("Two repairs under all 24 permutations of the colour names")


def certify(um, curriculum, dk, output):
    prove_laws(um, curriculum, dk, output, 10, lambda terms: [Disk(terms), Rescue(terms)],
               inspect, lambda row: row[0].broken)
    measure(um, output)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    certify(args.micromath, args.curriculum, args.dk, args.output)
