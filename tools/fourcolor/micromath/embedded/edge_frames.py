"""All nine old and new edge-name pairs are compulsory on one spherical opening.

The graph and its sample fields are checked directly. The universal claim
about every possible final colouring is a stock Micromath certificate.
"""
from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path
from struct import iter_unpack, unpack_from

from circuit import AND, FALSE, LEFT, NOT, RIGHT, TRUE
from layer_laws import Law
from paired_path import prove_chain
from port_surface import sphere
from readback import require
from reindex import PAIR

FOUR = "01203203321030121030312232011"
END4 = "01213203320132121030312232011"
FIVE = "01203203321030122132001130231"
END5 = "30101223321030122132001130231"
START = tuple(map(int, FIVE))
CENTER = {0, 3}
RIM = (2, 1, 4, 5, 10, 7)
EDGES = (
    (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 4), (1, 6),
    (1, 8), (1, 9), (2, 3), (2, 6), (2, 7), (3, 5), (3, 7), (3, 10),
    (4, 5), (4, 9), (4, 11), (5, 10), (5, 11), (6, 7), (6, 8), (6, 28),
    (7, 10), (7, 13), (7, 28), (8, 9), (8, 14), (8, 15), (8, 28), (9, 11),
    (9, 14), (9, 18), (10, 11), (10, 13), (10, 24), (11, 18), (11, 23), (11, 24),
    (12, 13), (12, 15), (12, 16), (12, 17), (12, 28), (13, 16), (13, 24), (13, 28),
    (14, 15), (14, 18), (14, 19), (14, 20), (15, 17), (15, 20), (15, 27), (15, 28),
    (16, 17), (16, 24), (16, 25), (17, 25), (17, 27), (18, 19), (18, 21), (18, 23),
    (19, 20), (19, 21), (19, 22), (20, 22), (20, 27), (21, 22), (21, 23), (21, 26),
    (22, 26), (22, 27), (23, 24), (23, 26), (24, 25), (24, 26), (25, 26), (25, 27),
    (26, 27),
)


def outside(a, edges=EDGES, start=START):
    return [(u, v) for u, v in edges if u not in CENTER and v not in CENTER
            and start[u] ^ start[v] == a]


def switched(adjacent, first, last, moves):
    """Check each listed set equals one actual component at the moment it moves."""
    field = list(first)
    for a, vertices in moves:
        start = min(vertices)
        require(start not in CENTER, "exterior")
        reached = {start}
        queue = [start]
        for i in queue:
            for j in adjacent[i] - CENTER - reached:
                if field[i] ^ field[j] == a:
                    reached.add(j)
                    queue.append(j)
        require(reached == vertices and a in (1, 2, 3), "component")
        for i in reached:
            field[i] ^= a
    require(all(i in CENTER or c == last[i] for i, c in enumerate(field)), "destination")


def samples():
    adjacent = sphere(29, EDGES)
    require(adjacent[0] == {3, *RIM[:4]} and adjacent[3] == {0, 2, *RIM[3:]}, "patch")
    require(all(v in adjacent[RIM[i-1]] for i, v in enumerate(RIM)), "rim")
    short = [(2, {13}), (1, {10, 11})]
    long = [(2, {2, 6}), (1, {1, 2}), (2, {4})]
    for first, last, expected, steps in ((FOUR, END4, 4, short), (FIVE, END5, 5, long)):
        p, q = map(lambda w: tuple(map(int, w)), (first, last))
        require(all(len(w) == 29 and set(w) == set(range(4)) for w in (p, q)), "palette")
        require([(a, b) for a, b in EDGES if p[a] == p[b]] == [(0, 3)], "opening")
        require(all(q[a] != q[b] for a, b in EDGES), "complete field")
        require(tuple(p[v] for v in RIM) == (2, 1, 3)*2, "staggered")
        switched(adjacent, p, q, steps)
        for i in range(3):
            reached = [RIM[i]]
            for v in reached:
                reached.extend(w for w in adjacent[v] - CENTER if w not in reached
                               and p[w] in (p[0], p[RIM[i]]))
            require((RIM[i+3] in reached) == (i != 0), "opposite links")
        frames = set()
        for t in combinations(sorted(set(range(29)) - CENTER), 3):
            edges = list(combinations(t, 2))
            if all(e in EDGES for e in edges):
                frames.add(tuple(sorted((p[i] ^ p[j], q[i] ^ q[j]) for i, j in edges)))
        require(len(frames) == expected, "number of relative frames")
        print(expected, "frames", sorted(frames))


class Row(Law):
    edges, start = EDGES, START

    def __init__(self, terms, k):
        super().__init__(terms, f"row{k}")
        fields = []
        for i in range(len(self.start)):
            x, y = 2+2*i, 3+2*i
            fields.append(((x, y), (y, x), (self.xor(x, y), y))[k])
        self.args = [self.sym(b) for colour in fields for b in colour]

        def proper(i, j):
            return self.any(map(self.xor, fields[i], fields[j]))

        def separated(a):
            cls = outside(a, self.edges, self.start)
            return -self.any(-self.xor(fields[i][0], fields[j][0]) for i, j in cls)

        self.finish([proper(i, j) for i, j in self.edges] +
                    [self.any(separated(a) for a in range(1, 4))])
        self.broken = terms.neg(self.goal)


def inspect(raw, cases, edges=EDGES, start=START):
    """Recover the three projections and the graph from serialized terms."""
    source = cases[0].terms.base
    end, size = unpack_from("<QQ", raw, 8)
    mark = 24 + 32*size
    require(raw[:8] == b"MiMATH\0\4" and raw[24:24+len(source)] == source, "foundation")
    require((end, size) == (size-4, size), "signature")
    truth, false, goal = unpack_from("<QQQ", raw, mark)
    require((truth, false) == (TRUE, FALSE), "roles")
    names = {}
    for k, (t, op, x, y) in enumerate(iter_unpack("<4Q", raw[24+len(source):mark]), 19):
        require(t == k and max(x, y) < t, "definition order")
        require(op in (AND, PAIR) or (op in (LEFT, RIGHT, NOT, FALSE) and x == y),
                "primitive")
        names[op, x, y] = t

    def position(k):
        count, root = 84, None
        while count > 1:
            half = (count+1)//2
            right = int(k >= half)
            root = right if root is None else names[LEFT+right, root, root]
            if right:
                k -= half
            count = count-half if right else half
        return root

    def read(w):
        return w if w > 0 else names[NOT, -w, -w]

    def meet(a, b):
        if a == TRUE or a == b:
            return b
        if b == TRUE:
            return a
        if a == -TRUE or b == -TRUE or a == -b:
            return -TRUE
        return names[AND, read(a), read(b)]

    def join(a, b):
        return -meet(-a, -b)

    def different(a, b):
        return meet(join(a, b), -meet(a, b))

    def tree(row):
        if len(row) == 1:
            return read(row[0])
        mid = (len(row)+1)//2
        return names[AND, tree(row[:mid]), tree(row[mid:])]

    def serial(row):
        a = TRUE
        for bit in row:
            a = meet(a, bit)
        return a

    width = 2*len(start)
    require(len({position(i) for i in range(width)}) == width, "distinct slots")
    roots = []
    for case in range(3):
        low, high = [], []
        for i in range(len(start)):
            x, y = position(2*i), position(2*i+1)
            low.append((x, y, different(x, y))[case])
            high.append((y, x, y)[case])
        proper = [join(different(low[i], low[j]), different(high[i], high[j]))
                  for i, j in edges]
        classes = [serial(different(low[i], low[j]) for i, j in outside(a, edges, start))
                   for a in (1, 2, 3)]
        roots.append(read(-tree(proper + [-serial(-t for t in classes)])))
    require(goal == tree(roots), "all three projections, all three original names")
    print("Decoded the nine obligations on one field of", width, "bits")


def certify(um, curriculum, dk, output):
    samples()
    prove_chain(um, curriculum, dk, output, Row, 3, 58, inspect, capacity=8)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("micromath", "curriculum", "dk", "output"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    certify(args.micromath, args.curriculum, args.dk, args.output)
