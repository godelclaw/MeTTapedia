"""What must a shared edge remember on three spherical triangulations?

The inputs list neighbours in cyclic order. The statement concerns one
common rule on unordered pairs of rooted records. A discrepancy at a
record means that changing its partner changes the answer. Micromath
checks the equivalence between a budget of two discrepancies with all
rings closed and one explicit assignment of the 73 edge bits.
"""

from argparse import ArgumentParser
from collections import defaultdict, deque
from functools import cache
from itertools import combinations
import json
from pathlib import Path
from struct import iter_unpack, unpack_from
import sys

from circuit import AND, FALSE, LEFT, NOT, RIGHT, TRUE
from edge_turns import Fan
from midpoint import prove_laws
from port_laws import measure
from readback import require


SPHERES = Path(__file__).with_name("circle_spheres.json")
ANSWER = 0x19FC1F980410F7064F0
WIDTH = 84


def start(row, i):
    return row[i:] + row[:i]


def check_sphere(rows):
    n = len(rows)
    require(sum(map(len, rows)) == 6*n-12, "Euler count")
    for x, row in enumerate(rows):
        require(5 <= len(row) == len(set(row)) and x not in row, "simple stars")
        for i, y in enumerate(row):
            require(0 <= y < n and x in rows[y], "edge reversal")
            z = row[i-1]
            require(rows[z][rows[z].index(x)-1] == y, "triangular face")
    seen, todo = set(), [0]
    while todo:
        x = todo.pop()
        if x not in seen:
            seen.add(x)
            todo.extend(rows[x])
    require(len(seen) == n, "connected rotation system")
    require(sum(len(r) >= 7 for r in rows) == 12, "twelve large vertices")


def record(rows, x, y, clipped=True):
    """The central word points at y. Each neighbouring word points back at x."""
    def word(v, u):
        row = rows[v]
        return tuple(min(7, len(rows[i])) if clipped else len(rows[i])
                     for i in start(row, row.index(u)))

    return word(x, y), tuple(word(t, x) for t in start(rows[x], rows[x].index(y)))


def closes(bits):
    step, position = 1, 0
    for bit in bits:
        position += step
        step *= 1-2*bit
    return (step, position % 3) == (1, 0)


def paint(rows, edge):
    """Read the actual vertex colours on both sides of each shared edge."""
    def mark(u, v):
        return ANSWER >> edge[u, v] & 1

    colours = {0: 0, rows[0][0]: 1, rows[0][1]: 2}
    todo = deque([(0, rows[0][0]), (rows[0][0], rows[0][1]), (rows[0][1], 0)])
    seen = set()
    while todo:
        u, v = todo.popleft()
        if (u, v) in seen:
            continue
        seen.add((u, v))
        i = rows[u].index(v)
        w, z = rows[u][(i+1) % len(rows[u])], rows[u][i-1]
        a = colours[w] if mark(u, v) else colours[w] ^ colours[u] ^ colours[v]
        require(colours.setdefault(z, a) == a, "agreement when a vertex is revisited")
        todo.extend([(u, z), (z, v)])
    require(len(colours) == len(rows), "all vertices reached")
    for u, row in enumerate(rows):
        for i, v in enumerate(row):
            require(colours[u] != colours[v], "proper colouring")
            same = colours[row[i-1]] == colours[row[(i+1) % len(row)]]
            require(mark(u, v) == same, "reconstructed mark")


def problem():
    maps = json.loads(SPHERES.read_text())
    require([len(r) for r in maps] == [87, 96, 86], "three sphere sizes")
    slots = []
    partners = defaultdict(set)
    for rows in maps:
        check_sphere(rows)
        f = {(x, y): record(rows, x, y) for x, row in enumerate(rows) for y in row}
        for (x, y), a in f.items():
            partners[a].add(f[y, x])
        local = defaultdict(set)
        for (x, y), a in f.items():
            local[a].add(f[y, x])
        require(all(len(s) == 1 for s in local.values()), "each sphere alone has one partner")
        slots.append(f)
    keys = sorted({tuple(sorted((a, b))) for a, bs in partners.items() for b in bs})
    require(len(keys) == 73 and len(partners) == 124, "joint and one-sided types")

    def index(a, b):
        return keys.index(tuple(sorted((a, b))))

    rings, exact = set(), {}
    for rows, f in zip(maps, slots):
        edge = {(x, y): index(a, f[y, x]) for (x, y), a in f.items()}
        for x, row in enumerate(rows):
            r = tuple(edge[x, y] for y in row)
            rings.add(min(start(r, i) for i in range(len(r))))
            require(closes(ANSWER >> i & 1 for i in r), "positive ring")
            for y in row:
                key = record(rows, x, y, clipped=False)
                bit = ANSWER >> edge[x, y] & 1
                require(exact.setdefault(key, bit) == bit, "exact degrees distinguish the choices")
        paint(rows, edge)
    require(len(rings) == 29 and all(1 <= len(bs) <= 2 for bs in partners.values()),
            "all cyclic rows and partner counts")
    possible = sorted(a for a, bs in partners.items() if len(bs) == 2)
    pairs = [tuple(index(a, b) for b in sorted(partners[a])) for a in possible]
    split = [j for j, (a, b) in enumerate(pairs) if (ANSWER >> a ^ ANSWER >> b) & 1]
    require(len(pairs) == 19 and split == [8, 15], "exactly two discrepancies")
    u, v = (possible[j] for j in split)
    require(tuple(start(t, 2) for t in u) == v, "same six-spoke neighbourhood")
    require(len(u[0]) == 6 and len(exact) == 163, "degree readout")
    # The two discrepancies read the same unclipped degree, even
    # though the initial spoke is different. Verify it at every use.
    patterns = set()
    for rows, f in zip(maps, slots):
        for (x, y), tag in f.items():
            if tag not in (u, v):
                continue
            k = 0 if tag == u else 2
            order = start(rows[x], rows[x].index(y)-k)
            d = record(rows, x, order[0], clipped=False)[1][0][3]
            s = tuple(ANSWER >> index(f[x, z], f[z, x]) & 1 for z in order)
            patterns.add((d, s))
    require(patterns == {(8, (1, 1, 1, 1, 1, 1)), (9, (0, 1, 0, 1, 1, 1))},
            "one extra degree shared by two spokes")
    return sorted(rings), pairs

class Common(Fan):
    def __init__(self, terms):
        super().__init__(terms, "common")
        rings, pairs = problem()
        require(len(terms.inputs) == WIDTH, "input width")

        def all_of(xs):
            if len(xs) == 1:
                return xs[0]
            m = (len(xs)+1)//2
            return self.both(all_of(xs[:m]), all_of(xs[m:]))

        def test(row):
            state = (-1, -1, -1)
            for i in row:
                state = self.link(state, (i+2, 1, -1))
            return -self.any(state)

        changes = [self.xor(i+2, j+2) for i, j in pairs]
        self.crossings = [self.sym(k) for k in changes]
        one = two = three = -1
        for bit in changes:
            three = self.any([three, self.both(two, bit)])
            two = self.any([two, self.both(one, bit)])
            one = self.any([one, bit])
        tests = [test(r) for r in rings]
        valid = all_of([t for t in tests if t != 1] + [-three])
        exact = all_of([i+2 if ANSWER >> i & 1 else -(i+2) for i in range(73)])
        self.finish([self.any([valid, exact]), -self.both(valid, exact)])
        self.impossible = self.sym(-valid)


def truth(t, inputs, defs):
    """Complete truth table in the stated input wires, lowest bit first."""
    width = 1 << len(inputs)
    full = (1 << width)-1
    values = {FALSE: 0, TRUE: full}
    for i, key in enumerate(inputs):
        n = 1 << i
        b = ((1 << n)-1) << n
        while 2*n < width:
            n *= 2
            b |= b << n
        values[key] = b

    @cache
    def read(w):
        if w in values:
            return values[w]
        op, a, b = defs[w]
        if op == NOT:
            require(a == b, "negation")
            return read(a) ^ full
        require(op == AND, "no additional inputs")
        return read(a) & read(b)

    return read(t)


def inspect(raw, cases):
    """Decode the actual Boolean assertion, including its 19 internal differences."""
    case, = cases
    end = 24 + 32*unpack_from("<Q", raw, 16)[0]
    goal = unpack_from("<QQQ", raw, end)[2]
    defs = {t: (op, x, y) for t, op, x, y in iter_unpack("<4Q", raw[24+32*22:end])}
    by_args = {args: t for t, args in defs.items()}

    def projection(t, n):
        if n == 1:
            return [t]
        return (projection(by_args[LEFT, t, t], (n+1)//2)
                + projection(by_args[RIGHT, t, t], n//2))

    def split(t):
        op, x, y = defs[t]
        require(op == AND, "conjunction")
        return x, y

    def neg(t):
        op, x, y = defs[t]
        require(op == NOT and x == y, "negation")
        return x

    def bundle(t, n):
        if n == 1:
            return [t]
        x, y = split(t)
        return bundle(x, (n+1)//2) + bundle(y, n//2)

    wires = projection(0, WIDTH//2) + projection(1, WIDTH//2)
    require(len(set(wires)) == WIDTH, "distinct projected inputs")
    either, exclusive = split(neg(goal))
    a, b = split(neg(exclusive))
    require(tuple(map(neg, split(neg(either)))) == (a, b), "equivalence")
    rings, pairs = problem()
    # The circuit simplifies one cyclic row to the constant true.
    # Check that separately for every assignment before omitting it.
    tables = []
    for row in rings:
        keys = sorted(set(row))
        size = 1 << len(keys)
        valid = sum(1 << v for v in range(size)
                    if closes(v >> keys.index(i) & 1 for i in row))
        if valid != (1 << size)-1:
            tables.append(([wires[i] for i in keys], valid))
    require(len(tables) == 28, "one unconditional ring")
    *tests, bound = bundle(a, len(tables)+1)
    for t, (ids, valid) in zip(tests, tables, strict=True):
        require(truth(t, ids, defs) == valid, "full ring truth table")
    for t, (i, j) in zip(case.crossings, pairs, strict=True):
        require(truth(t, [wires[i], wires[j]], defs) == 0b0110, "change of partner")
    require(len(set(case.crossings)) == 19, "distinct comparison wires")
    target = sum(1 << sum(1 << i for i in p)
                 for d in range(3) for p in combinations(range(19), d))
    require(truth(bound, case.crossings, defs) == target, "at most two differences")
    for i, t in enumerate(bundle(b, 73)):
        require(truth(t, [wires[i]], defs) == (2 if ANSWER >> i & 1 else 1),
                "exact answer literal")


def main(um, bridge, dk, folder):
    prove_laws(um, bridge, dk, folder, 8, lambda t: [Common(t)],
               inspect, lambda cases: cases[0].impossible)
    sys.path.insert(0, str(bridge))
    measure(um, folder)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for argument in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(argument, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    main(args.micromath, args.curriculum, args.dk, args.output)
