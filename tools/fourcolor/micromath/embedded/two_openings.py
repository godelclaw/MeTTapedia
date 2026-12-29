"""Why one vertex must be revisited, and how two regions interact.

The first assertion rules out a proper target avoiding all the listed
asymmetric cycles of requests, with either end of the edge left out.
The second is a graph-independent rule for the new conflicts from two
disjoint moves. Both statements have universally quantified inputs.
"""

from argparse import ArgumentParser
from pathlib import Path
from struct import iter_unpack, unpack_from

from circuit import AND, FALSE, LEFT, NOT, RIGHT, TRUE
from layer_laws import Law
from midpoint import prove_laws
from port_laws import measure
from port_surface import sphere
from readback import require

OLD = tuple(map(int, "01202303231020133023001121321"))
EDGES = (
    (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 4),
    (1, 6), (1, 8), (1, 9), (2, 3), (2, 6), (2, 7), (3, 5),
    (3, 7), (3, 10), (4, 5), (4, 9), (4, 11), (5, 10), (5, 11),
    (6, 7), (6, 8), (6, 28), (7, 10), (7, 13), (7, 28), (8, 9),
    (8, 14), (8, 15), (8, 28), (9, 11), (9, 14), (9, 18), (10, 11),
    (10, 13), (10, 24), (11, 18), (11, 23), (11, 24), (12, 13), (12, 15),
    (12, 16), (12, 17), (12, 28), (13, 16), (13, 24), (13, 28), (14, 15),
    (14, 18), (14, 19), (14, 20), (15, 17), (15, 20), (15, 27), (15, 28),
    (16, 17), (16, 24), (16, 25), (17, 25), (17, 27), (18, 19), (18, 21),
    (18, 23), (19, 20), (19, 21), (19, 22), (20, 22), (20, 27), (21, 22),
    (21, 23), (21, 26), (22, 26), (22, 27), (23, 24), (23, 26), (24, 25),
    (24, 26), (25, 26), (25, 27), (26, 27),
)
# Every tuple gives a cycle in directed order. The order and asymmetry
# are checked below before accepting any of its constraints.
CYCLES = (
    (1, 4, 9), (1, 6, 2), (1, 8, 9),
    (1, 9, 4), (1, 9, 8), (2, 6, 7),
    (2, 7, 6), (4, 9, 11), (4, 11, 5),
    (5, 10, 11), (5, 11, 10), (6, 28, 7),
    (6, 28, 8), (7, 13, 10), (7, 13, 28),
    (7, 28, 13), (8, 15, 14), (9, 11, 18),
    (9, 18, 14), (10, 24, 11), (10, 24, 13),
    (11, 18, 23), (11, 23, 24), (11, 24, 23),
    (12, 13, 16), (12, 13, 28), (12, 15, 17),
    (12, 15, 28), (12, 16, 17), (12, 17, 15),
    (12, 28, 13), (12, 28, 15), (13, 16, 24),
    (14, 18, 19), (14, 19, 18), (14, 19, 20),
    (14, 20, 15), (15, 17, 27), (15, 20, 27),
    (15, 27, 20), (16, 17, 25), (16, 24, 25),
    (16, 25, 17), (16, 25, 24), (17, 25, 27),
    (17, 27, 25), (18, 19, 21), (18, 21, 19),
    (18, 21, 23), (18, 23, 21), (19, 20, 22),
    (19, 22, 21), (20, 22, 27), (20, 27, 22),
    (21, 23, 26), (22, 26, 27), (22, 27, 26),
    (23, 26, 24), (25, 26, 27), (25, 27, 26),
    (1, 6, 7, 2), (2, 6, 28, 7), (4, 11, 10, 5),
    (6, 7, 28, 8), (7, 13, 24, 10), (9, 14, 18, 11),
    (10, 24, 16, 13), (12, 15, 28, 13), (13, 16, 25, 24),
    (14, 18, 21, 19), (14, 20, 27, 15), (15, 17, 25, 27),
    (16, 17, 27, 25), (16, 24, 25, 17), (18, 19, 21, 23),
    (18, 23, 26, 21), (20, 22, 26, 27), (1, 6, 7, 28, 8),
    (1, 8, 6, 7, 2), (1, 9, 11, 5, 4), (2, 6, 28, 13, 7),
    (4, 9, 11, 10, 5), (5, 10, 24, 23, 11), (9, 18, 23, 24, 11),
    (11, 18, 23, 26, 24), (11, 23, 26, 21, 18), (11, 24, 26, 21, 18),
    (12, 16, 25, 24, 13), (12, 28, 13, 16, 17), (12, 28, 15, 17, 16),
    (13, 16, 25, 26, 24), (14, 15, 27, 22, 19), (14, 19, 20, 27, 15),
    (14, 20, 27, 17, 15), (14, 20, 27, 22, 19), (18, 23, 26, 22, 19),
    (18, 23, 26, 22, 21), (19, 22, 27, 26, 21), (1, 6, 28, 15, 14, 9),
    (1, 8, 9, 11, 5, 4), (1, 8, 28, 6, 7, 2), (8, 15, 20, 19, 18, 9),
    (11, 18, 19, 22, 26, 24), (11, 24, 23, 26, 21, 18), (14, 19, 20, 27, 17, 15),
    (19, 22, 27, 25, 26, 21), (21, 22, 27, 25, 24, 23), (1, 6, 7, 13, 24, 11, 4),
    (1, 6, 7, 13, 24, 11, 9), (7, 28, 8, 15, 17, 16, 13), (8, 14, 20, 27, 17, 12, 28),
    (9, 14, 20, 22, 21, 23, 18), (15, 27, 25, 26, 21, 19, 20), (1, 8, 6, 7, 13, 24, 11, 4),
    (6, 7, 13, 16, 17, 12, 28, 8), (8, 14, 18, 23, 24, 16, 12, 28), (9, 11, 23, 21, 22, 20, 19, 18),
    (12, 13, 28, 15, 14, 20, 27, 17), (12, 15, 14, 19, 22, 26, 25, 16), (4, 11, 10, 24, 16, 12, 15, 8, 9),
    (11, 24, 13, 16, 25, 26, 22, 21, 18), (13, 16, 25, 26, 22, 19, 14, 15, 28), (1, 9, 11, 5, 10, 24, 23, 18, 14, 8),
    (4, 5, 11, 10, 24, 16, 12, 15, 8, 9), (11, 24, 13, 16, 25, 26, 22, 19, 14, 18), (12, 13, 16, 25, 26, 22, 19, 14, 20, 27, 17),
    (3, 10, 5), (1, 8, 6, 7, 3, 2), (2, 3, 10, 13, 28, 6),
    (1, 9, 11, 5, 3, 7, 2), (1, 9, 11, 5, 3, 7, 28, 8), (0, 4, 1),
    (0, 5, 4), (0, 1, 9, 11, 5), (0, 2, 6, 8, 9, 4),
    (0, 4, 1, 9, 11, 5), (0, 5, 10, 7, 13, 24, 11, 4),
)


def replay():
    graph = sphere(len(OLD), EDGES)
    require(len(graph[0]) == len(graph[3]) == 5, "two degrees")
    require(graph[0] & graph[3] == {2, 5} and len(graph[2]) == len(graph[5]) == 5,
            "four pentagons")

    def moves(p, m):
        for a in range(1, 4):
            used = {m}
            for i in range(len(p)):
                if i not in used:
                    queue = [i]
                    used.add(i)
                    for j in queue:
                        for k in graph[j]:
                            if k not in used and p[j] ^ p[k] == a:
                                queue.append(k)
                                used.add(k)
                    yield a, set(queue)

    def update(p, a, part):
        return tuple(v ^ a if i in part else v for i, v in enumerate(p))

    def fixed(p, m):
        return len({p[i] for i in graph[m]}) < 4

    def check(m):
        fields = [OLD]
        for p in fields:
            require(not fixed(p, m), "unexpected exit")
            for a, part in moves(p, m):
                if all(p[i] == OLD[i] for i in part):
                    q = update(p, a, part)
                    if q not in fields:
                        fields.append(q)
        require(len(fields) == (34 if m == 0 else 42), "single-visit fields")

        # A stronger restriction. Permit at most one extra visit in total.
        layer = {(OLD, None)}
        exits = set()
        while layer:
            rest = set()
            for p, extra in layer:
                if fixed(p, m):
                    exits.add(extra)
                    continue
                for a, part in moves(p, m):
                    repeat = [i for i in part if p[i] != OLD[i]]
                    if repeat and (extra is not None or len(repeat) != 1):
                        continue
                    rest.add((update(p, a, part), repeat[0] if repeat else extra))
            layer = rest
        require(exits == (set() if m == 0 else {0, 7, 9, 11, 13}), "one extra visit")

        p = OLD
        used, repeated = set(), set()
        last = ((1, 5), (2, 2))
        for a, start in ((1, 4), (3, 5)) + (last if m == 0 else last[::-1]):
            part, = [s for c, s in moves(p, m) if c == a and start in s]
            repeated.update(used & part)
            used.update(part)
            p = update(p, a, part)
        require(repeated == {5} and fixed(p, m), "one repeated site")
        spare, = set(range(4)) - {p[i] for i in graph[m]}
        result = tuple(spare if i == m else c for i, c in enumerate(p))
        require(all(result[i] != result[j] for i, j in EDGES), "complete field")
        print("Open", m, "single-visit fields", len(fields), "one extra visit", sorted(exits))
        return result

    require(check(0) == check(3), "common destination")


class Requests(Law):
    def __init__(self, terms):
        super().__init__(terms, "requests")
        side = 2  # false removes vertex 0, true removes vertex 3

        def wire(i, c):
            return 3 + 4*i + c

        rows = [self.any(wire(i, c) for c in range(4)) for i in range(len(OLD))]
        rows.extend(-self.both(wire(i, c), wire(j, c)) for i, j in EDGES for c in range(4))
        for ring in CYCLES:
            hit = 1
            if 0 in ring:
                hit = side
            if 3 in ring:
                hit = -side
            for i, j in zip(ring, ring[1:] + ring[:1]):
                hit = self.both(hit, wire(i, OLD[j]))
            rows.append(-hit)
        self.finish(rows)
        self.broken = terms.neg(self.goal)


class Seam(Law):
    """Values at the two ends of an arbitrary edge before and after the moves."""

    def __init__(self, terms):
        super().__init__(terms, "seam")
        x, y, a, b = [(i, i+1) for i in range(2, 10, 2)]
        u, v, s, t = range(10, 14)

        def add(i, j):
            return tuple(map(self.xor, i, j))

        def move(i, left, right):
            return add(i, tuple(self.any([self.both(left, h), self.both(right, k)])
                                for h, k in zip(a, b)))

        def equal(i, j):
            return -self.any(add(i, j))

        different = add(x, y)
        cross = self.any([self.both(u, t), self.both(v, s)])
        fresh = -self.any([u, v])
        other = -self.any([s, t])
        west = self.any([self.both(u, other), self.both(s, fresh)])
        east = self.any([self.both(v, other), self.both(t, fresh)])
        guard = [self.any(a), self.any(b), -equal(a, b), -self.both(u, v), -self.both(s, t),
                 self.any([cross, -equal(x, y)]),
                 -self.both(west, equal(different, a)), -self.both(east, equal(different, b))]
        actual = equal(move(x, u, v), move(y, s, t))
        predicted = self.both(cross, equal(different, add(a, b)))
        self.finish([-self.any(-c for c in guard), self.xor(actual, predicted)])
        self.observed = list(map(self.sym, (actual, predicted)))


def inspect(raw, cases):
    """Decode each input and constraint independently of the SAT proof."""
    require(len(cases) == 2, "two laws")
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


    trap, seam = split(goal)
    original = [e for e in EDGES if OLD[e[0]] == OLD[e[1]]]
    require(original == [(0, 3)] and len(OLD) == 29, "defect")
    require(len(set(EDGES)) == 81 and all(0 <= i < j < 29 for i, j in EDGES), "links")
    slots = {position(k+1): divmod(k, 4) for k in range(4*len(OLD))}
    side = position(0)
    require(len(slots) == 116 and side not in slots, "117 independent bits")
    rows = list(leaves(complement(trap)))
    for i, row in enumerate(rows[:29]):
        xy, z = split(row)
        ab, c = split(xy)
        choices = [slots[complement(t)] for t in (*split(ab), c, z)]
        require(choices == [(i, j) for j in range(4)], "nonempty list")
    stop = 29 + 4*len(EDGES)
    arcs = [tuple(slots[t] for t in split(row)) for row in rows[29:stop]]
    require(arcs == [((i, c), (j, c)) for i, j in EDGES for c in range(4)], "all inequalities")

    def labels(t):
        if t in slots or t == side or t == names[NOT, side, side]:
            return [t]
        x, y = split(t)
        return labels(x) + labels(y)

    require(len(rows) == stop + len(CYCLES), "complete rows")
    for row, ring in zip(rows[stop:], CYCLES):
        require(len(ring) >= 3 and not {0, 3}.issubset(ring), "available cycle")
        pairs = list(zip(ring, ring[1:] + ring[:1]))
        require(all(tuple(sorted(e)) in EDGES for e in pairs), "adjacencies")
        require(any(OLD[i] != OLD[k] for i, k in zip(ring, ring[2:] + ring[:2])),
                "nonreciprocal request")
        key = labels(row)
        if 0 in ring:
            require(key.pop(0) == side, "only when 3 is absent")
        if 3 in ring:
            require(complement(key.pop(0)) == side, "only when 0 is absent")
        require([slots[k] for k in key] == [(i, OLD[j]) for i, j in pairs], "requests")
    print(len(CYCLES), "checked cycles, both openings, 117 independent choices")

    condition, mismatch = split(complement(seam))
    measured, forecast = cases[1].observed
    for code in range(4096):
        state = {TRUE: True, FALSE: False}
        state.update((position(i), bool(code & (1 << i))) for i in range(12))
        for k, (op, x, y) in defs.items():
            if op == AND and x in state and y in state:
                state[k] = state[x] and state[y]
            if op == NOT and x in state:
                state[k] = not state[x]
        x, y, a, b, j, k = [(code >> (2*i)) & 3 for i in range(6)]
        cross = bool((j & 1 and k & 2) or (j & 2 and k & 1))
        delta = [0, a, b, a | b]
        ok = (0 < a != b > 0 and 3 not in (j, k) and (cross or x != y) and
              ({j, k} != {0, 1} or x ^ y != a) and ({j, k} != {0, 2} or x ^ y != b))
        conflict = (x ^ delta[j]) == (y ^ delta[k])
        predicted = cross and (x ^ y) == (a ^ b)
        require(state[condition] == ok, "seam hypotheses")
        require(state[measured] == conflict and state[forecast] == predicted, "edge tests")
        require(state[mismatch] == (conflict != predicted) and state[seam], "exact rule")
    print("Both directions of the seam criterion on all 4096 inputs")


def certify(um, curriculum, dk, output):
    replay()
    prove_laws(um, curriculum, dk, output, 10, lambda terms: [Requests(terms), Seam(terms)],
               inspect, lambda row: row[0].broken)
    measure(um, output)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    certify(args.micromath, args.curriculum, args.dk, args.output)
