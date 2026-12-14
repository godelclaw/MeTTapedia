"""Paired signs on cylinders, and an exhaustive test on the fixed 19-vertex sphere.

The cylinder construction uses no search. The separate 19- and 42-vertex
obstructions use exhaustive sign propagation.
"""

from collections import Counter
from itertools import combinations
import json
from pathlib import Path


def check(ok):
    if not ok:
        raise ValueError("invalid input or incompatible choices")


def key(*xs):
    return tuple(sorted(xs))


def reconstruct(data):
    rows = data["rows"]
    check(set(data) == {"rows", "pairs", "minus", "plus"})
    signs = {}

    def sign(face, value):
        f = key(*face)
        check(f not in signs)
        signs[f] = value

    for a, b, x, y in data["pairs"]:
        sign((a, b, x), 1)
        sign((a, b, y), -1)
    for f in data["minus"]:
        sign(f, -1)
    for f in data["plus"]:
        sign(f, 1)
    visits = Counter()
    for i, row in enumerate(rows):
        check(len(set(row)) == len(row) >= 5)
        turns = []
        for j, k in zip(row, row[1:] + row[:1]):
            check(0 <= j < len(rows) and j != i)
            check(rows[j][rows[j].index(i) - 1] == k)
            f = key(i, j, k)
            visits[f] += 1
            turns.append(signs[f])
        check(sum(turns) % 3 == 0)
    check(set(visits) == set(signs) and set(visits.values()) == {3})
    check(2 * len(rows) - sum(map(len, rows)) + 2 * len(signs) == 4)

    # Circle each vertex once. A plus advances through edge names 1,2,3.
    edge = {key(0, rows[0][0]): 1}
    todo, done = [0], set()
    while todo:
        i = todo.pop()
        if i in done:
            continue
        done.add(i)
        row = rows[i]
        start = next(j for j, x in enumerate(row) if key(i, x) in edge)
        row = row[start:] + row[:start]
        for j, k in zip(row, row[1:] + row[:1]):
            target = 1 + (edge[key(i, j)] - 1 + signs[key(i, j, k)]) % 3
            check(edge.setdefault(key(i, k), target) == target)
            todo.append(j)
    check(len(done) == len(rows))

    colour = {0: 0}
    todo = [0]
    while todo:
        i = todo.pop()
        for j in rows[i]:
            if j not in colour:
                todo.append(j)
            target = colour[i] ^ edge[key(i, j)]
            check(colour.setdefault(j, target) == target and target != colour[i])
    return "".join(str(colour[i]) for i in range(len(rows)))


def seed(width):
    p = width % 2
    n = (width - 3 * p) // 2

    def fill(a, b):
        return tuple(1 if x == "+" else -1 for x in a * p + b * n)

    return fill("+++", "+-"), fill("+-+", "++"), fill("++-", "++"), fill("+++", "+-")


def advance(p):
    C, A, B, D = p

    def neg(w):
        return tuple(-x for x in w)

    def shift(w):
        return w[1:] + w[:1]

    return neg(D), neg(B), neg(shift(A)), neg(shift(C))


def cylinder(width, height):
    """Read the real rotation from coherently oriented triangles."""
    check(width >= 5 and height >= 1)
    n = 2 + (height + 1) * width
    rows = [{} for _ in range(n)]

    def v(j, i):
        return 2 + j * width + i % width

    F = {}

    def add(face, x):
        key = tuple(sorted(face))
        check(x in (-1, 1) and key not in F)
        F[key] = x
        for a, b, c in zip(face, face[1:] + face[:1], face[2:] + face[:2]):
            check(b not in rows[a])
            rows[a][b] = c
        return key

    pairs = []

    def pair(f, g):
        a, b = set(f), set(g)
        check(len(a & b) == 2 and F[f] + F[g] == 0)
        if F[f] < 0:
            a, b = b, a
        pairs.append([*sorted(a & b), *list(a - b), *list(b - a)])

    lower = []
    p = seed(width)
    top = [add((0, v(0, i), v(0, i + 1)), x) for i, x in enumerate(p[0])]
    for j in range(height):
        C, A, B, D = p
        check(sum(C) % 3 == sum(D) % 3 == 0)
        check(
            all(
                (C[i - 1] + C[i] + A[i - 1] + A[i] + B[i - 1]) % 3 == 0
                for i in range(width)
            )
        )
        check(
            all(
                (D[i - 1] + D[i] + B[i - 1] + B[i] + A[i]) % 3 == 0
                for i in range(width)
            )
        )
        upper = [add((v(j, i + 1), v(j, i), v(j + 1, i)), x) for i, x in enumerate(A)]
        if j > 0:
            for a, b in zip(upper, lower, strict=True):
                pair(a, b)
        else:
            first = upper
        lower = [
            add((v(j, i + 1), v(j + 1, i), v(j + 1, i + 1)), x) for i, x in enumerate(B)
        ]
        p = advance(p)
    bottom = [add((1, v(height, i + 1), v(height, i)), x) for i, x in enumerate(D)]
    for cap, rim in [(top, first), (bottom, lower)]:
        for a, b in zip(cap, rim):
            if F[a] + F[b] == 0:
                pair(a, b)
    singles = set(F)
    for a, b, x, y in pairs:
        for z in (x, y):
            singles.remove(tuple(sorted((a, b, z))))
    for j, row in enumerate(rows):
        seq = [min(row)]
        while row[seq[-1]] != seq[0]:
            seq.append(row[seq[-1]])
            check(len(seq) <= len(row))
        check(len(seq) == len(row))
        rows[j] = seq
    data = dict(
        rows=rows,
        pairs=pairs,
        plus=sorted(f for f in singles if F[f] > 0),
        minus=sorted(f for f in singles if F[f] < 0),
    )
    word = reconstruct(data)
    check(len(singles) == 2 * width + 2 * (width % 2))
    return n, len(singles), word


def fields(rows, F, frozen=()):
    """Enumerate all legal fields up to global reversal.

    At a star with one missing sign the residue forces it or is zero,
    in which case neither possible sign works. Branch on both signs
    otherwise. Every star is checked as soon as its last entry is set.
    """
    stars = [set(j for j, f in enumerate(F) if v in f) for v in range(len(rows))]
    # An additional equation s_i+s_j=0 for each frozen pair. We allow
    # either orientation and release every other sign in the sphere.
    stars.extend(map(set, frozen))
    inc = [[v for v, s in enumerate(stars) if i in s] for i in range(len(F))]
    values = [0] * len(F)
    total = [0] * len(stars)

    def visit(i, s):
        if not s:
            return
        values[i] = s
        for v in inc[i]:
            stars[v].remove(i)
            total[v] += s
        if all(stars[v] or total[v] % 3 == 0 for v in inc[i]):
            count, v = min(
                ((len(q), v) for v, q in enumerate(stars) if q), default=(0, None)
            )
            if not count:
                yield tuple(values)
            elif count == 1:
                yield from visit(next(iter(stars[v])), (1 - total[v]) % 3 - 1)
            else:
                j = min(stars[v], key=lambda j: sum(len(stars[w]) for w in inc[j]))
                yield from visit(j, 1)
                yield from visit(j, -1)
        for v in inc[i]:
            total[v] -= s
            stars[v].add(i)
        values[i] = 0

    yield from visit(0, 1)


def opposite_matching(vals, adj):
    """Maximum matching of positive faces to adjacent negative faces."""
    pairs = {}

    def augment(j):
        for k in adj[j]:
            if k in visited or vals[k] == 1:
                continue
            visited.add(k)
            if k not in pairs or augment(pairs[k]):
                pairs[k] = j
                return True
        return False

    for j, v in enumerate(vals):
        if v == 1:
            visited = set()
            augment(j)
    # Independent upper bound. Every admissible pair must use at least
    # one vertex of this cover. Its cardinality equals our packing size.
    positive = {j for j, v in enumerate(vals) if v == 1}
    check(len(set(pairs.values())) == len(pairs))
    check(all(i in adj[j] and vals[i] < 0 < vals[j] for i, j in pairs.items()))
    left = positive - set(pairs.values())
    right = set()
    queue = list(left)
    while queue:
        j = queue.pop()
        for i in adj[j]:
            if vals[i] == 1 or i in right:
                continue
            right.add(i)
            check(i in pairs)
            if pairs[i] not in left:
                left.add(pairs[i])
                queue.append(pairs[i])
    cover = (positive - left) | right
    check(len(cover) == len(pairs))
    check(
        all(j in cover or i in cover for j in positive for i in adj[j] if vals[i] < 0)
    )
    return pairs


def geometry(rows):
    F = sorted(
        {key(i, x, y) for i, r in enumerate(rows) for x, y in zip(r, r[1:] + r[:1])}
    )
    edges = {}
    for j, f in enumerate(F):
        for e in combinations(f, 2):
            edges.setdefault(e, []).append(j)
    adj = [[] for _ in F]
    for j, k in edges.values():
        adj[j].append(k)
        adj[k].append(j)

    return F, edges, adj


def recover(rows, F, best, witness):
    check(all(witness[i] < 0 < witness[j] for i, j in best.items()))
    data = dict(rows=rows, plus=[], minus=[], pairs=[])
    for i, j in best.items():
        a, b = set(F[i]), set(F[j])
        data["pairs"].append([*sorted(a & b), *sorted(b - a), *sorted(a - b)])
    for i, f in enumerate(F):
        if i not in best and i not in best.values():
            data["plus" if witness[i] == 1 else "minus"].append(f)
    return reconstruct(data)


def obstruction():
    rows = json.loads(Path(__file__).with_name("turn19.json").read_text())
    F, edges, adj = geometry(rows)
    # A geometric packing. Its existence gives the lower bound fourteen.
    proposed = [
        (0, 3),
        (1, 2),
        (1, 5),
        (1, 8),
        (2, 9),
        (4, 11),
        (6, 10),
        (7, 12),
        (7, 14),
        (8, 13),
        (9, 11),
        (9, 17),
        (11, 15),
        (16, 18),
    ]
    used = {j for edge in proposed for j in edges[edge]}
    check(len(used) == 28)
    r = Counter(v for edge in proposed for v in edge)
    check(all(r[v] <= {5: 1, 6: 3}[len(row)] for v, row in enumerate(rows)))
    singles = [f for j, f in enumerate(F) if j not in used]
    check(
        singles
        == [
            (0, 4, 5),
            (4, 5, 12),
            (8, 14, 16),
            (10, 13, 17),
            (13, 16, 17),
            (14, 15, 18),
        ]
    )
    tips = [set(F[i]) ^ set(F[j]) for i, j in (edges[e] for e in proposed)]
    # Coefficients and number of uncancelled tips in the four cut equations.
    for region, coeffs, exposed in [
        ({0, 6, 7, 16}, "101010", 0),
        ({3, 10, 12, 18}, "010101", 0),
        ({4}, "110000", 1),
        ({2, 4, 13}, "110110", 0),
    ]:
        check([len(region.intersection(f)) for f in singles] == list(map(int, coeffs)))
        check(sum(len(region & xy) == 1 for xy in tips) == exposed)

    hist, colouring = optimum(rows, F, adj)
    check(sum(hist.values()) == 64 and max(hist) == 13)
    return sorted(hist.items()), colouring


def optimum(rows, F, adj):
    hist = Counter()
    best = {}
    for vals in fields(rows, F):
        pairs = opposite_matching(vals, adj)
        hist[len(pairs)] += 1
        if len(pairs) > len(best):
            best, witness = pairs, vals
    return hist, recover(rows, F, best, witness)


def switch_region():
    """Release every pair that touches a closed region of the tip graph.

    On the first midpoint subdivision this fails even with arbitrary
    reorientation of the other pairs. One more layer permits a repair.
    """
    from refinement import icosahedron, refine

    rows, _ = refine(icosahedron(), [0] * 12)
    F, edges, adj = geometry(rows)
    proposed = [
        (0, 12),
        (1, 12),
        (2, 21),
        (3, 14),
        (4, 15),
        (5, 27),
        (6, 19),
        (7, 23),
        (8, 26),
        (9, 29),
        (10, 20),
        (11, 34),
        (13, 14),
        (13, 17),
        (14, 15),
        (15, 16),
        (16, 18),
        (17, 19),
        (18, 20),
        (19, 20),
        (21, 25),
        (22, 23),
        (24, 26),
        (25, 26),
        (27, 29),
        (28, 29),
        (30, 31),
        (32, 34),
        (33, 34),
        (35, 36),
        (37, 38),
        (39, 40),
    ]
    packing = [edges[e] for e in proposed]
    used = {i for ij in packing for i in ij}
    check(len(used) == 64)
    r = Counter(v for edge in proposed for v in edge)
    check(all(r[v] <= {5: 1, 6: 3}[len(row)] for v, row in enumerate(rows)))

    region = {0, 21, 24, 27}
    tips = [set(F[i]) ^ set(F[j]) for i, j in packing]
    check(all(len(xy & region) != 1 for xy in tips))
    check(
        [f for i, f in enumerate(F) if i not in used and region.intersection(f)]
        == [(4, 24, 28)]
    )

    def retain(zone):
        return [
            (i, j)
            for i, j in packing
            if not (zone.intersection(F[i]) or zone.intersection(F[j]))
        ]

    outside = retain(region)
    check(len(outside) == 21 and next(fields(rows, F, outside), None) is None)
    larger = region.union(*(rows[i] for i in region))
    frozen = retain(larger)
    check(len(larger) == 19 and len(frozen) == 11)
    fixed = {j for ij in frozen for j in ij}
    free = [
        [] if j in fixed else [k for k in row if k not in fixed]
        for j, row in enumerate(adj)
    ]
    for vals in fields(rows, F, frozen):
        pairs = opposite_matching(vals, free)
        for i, j in frozen:
            if vals[i] > 0:
                i, j = j, i
            pairs[i] = j
        if len(pairs) == 32:
            return recover(rows, F, pairs, vals)
    raise ValueError("no repaired packing")


if __name__ == "__main__":
    print("Maximum pairs per signing and one recovered colouring", obstruction())
    print("Repaired subdivision", switch_region())
    for width in (5, 6, 7, 8, 17, 100):
        for height in (1, 2, 3, 14, 55):
            size, singles, word = cylinder(width, height)
            print(width, height, size, singles, word[:24])
