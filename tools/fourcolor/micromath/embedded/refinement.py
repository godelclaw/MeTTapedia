"""Find the limit of repeating low/high choices on midpoint subdivisions.

Run with Python 3.10 or later. This is a finite program check, independent
of both the bounded Micromath certificate and the Lean recognition proof.
"""

from collections import Counter
from itertools import product

from sphere import RULES, encode, require, run


def icosahedron():
    """Two staggered pentagons and their poles in cyclic neighbour order."""

    def a(i):
        return 1 + i % 5

    def b(i):
        return 6 + i % 5

    north = [a(i) for i in reversed(range(5))]
    south = [b(i) for i in range(5)]
    top = [[a(i + 1), b(i), b(i - 1), a(i - 1), 0] for i in range(5)]
    bottom = [[b(i + 1), 11, b(i - 1), a(i), a(i + 1)] for i in range(5)]
    return [north, *top, *bottom, south]


def refine(rows, field):
    """Split every triangular face into four, lifting one complete field."""
    n = len(rows)
    edges = [(i, j) for i, row in enumerate(rows) for j in sorted(row) if i < j]
    mid = {e: i for i, e in enumerate(edges, n)}

    def at(i, j):
        return mid[min(i, j), max(i, j)]

    fine = [[at(i, j) for j in row] for i, row in enumerate(rows)]
    for i, j in edges:
        k = rows[i].index(j)
        a, b = rows[i][(k + 1) % len(rows[i])], rows[i][k - 1]
        fine.append([i, at(i, b), at(j, b), j, at(j, a), at(i, a)])
    return fine, [0] * n + [field[i] ^ field[j] for i, j in edges]


def common_order(rows):
    """Check all choices of centre, spoke, orientation and corner ties."""
    n = len(rows)
    first = None
    starts = 0
    for rotation in (rows, [row[::-1] for row in rows]):
        for i, row in enumerate(rotation):
            if len(row) != 5:
                continue
            for j in row:
                _, edges, faces = encode(rotation, i, j)
                # k is first revealed when its first pair (u,v) is scanned.
                # If two vertices had the same such pair, both orders would
                # have to be considered. This never happens on these inputs.
                reveal = {}
                for u, v, k in sorted(faces):
                    if k >= 6:
                        reveal.setdefault(k, (u, v))
                require(list(reveal) == list(range(6, n)), "order")
                require(len(set(reveal.values())) == n - 6, "tied discoveries")
                if first is None:
                    first = edges, faces
                require(first == (edges, faces), "different rooted map")
                starts += 1
    require(starts == 120, "oriented starts")
    return first[0]


def seeds():
    for centre, *rim in product("0123", repeat=6):
        if centre not in rim and all(a != b for a, b in zip(rim, rim[1:] + rim[:1])):
            yield centre + "".join(rim)


def probe(rows, field):
    n = len(rows)
    require(len(field) == n and set(field) <= set(range(4)), "palette")
    require(
        all(field[i] != field[j] for i, row in enumerate(rows) for j in row), "lift"
    )
    edges = common_order(rows)
    pred = [[i for i in range(j) if (i, j) in edges] for j in range(n)]

    def length(seed, rule):
        c = list(map(int, seed))
        for j in range(6, n):
            used = 0
            for i in pred[j]:
                used |= 1 << c[i]
            free = 15 ^ used
            if not free:
                break
            choice = free if rule[(j - 6) % 5] == "H" else free & -free
            c.append(choice.bit_length() - 1)
        require(c == run(n, edges, seed, rule), "disagreeing implementations")
        return len(c)

    kept = sum(length(*r) == n for r in RULES)
    hist = Counter(length(s, r) for s in seeds() for r in product("LH", repeat=5))
    require(sum(hist.values()) == 3840, "seed and schedule count")
    return n, kept, hist[n], max(hist)


def main():
    rows = icosahedron()
    names, edges, _ = encode(rows, 0, rows[0][0])
    field = dict(zip(names, run(12, edges, *RULES[1]), strict=True))
    field = [field[i] for i in range(len(rows))]
    print("order  ten  all-3840  longest")
    for expected in [(12, 5, 1632, 12), (42, 0, 328, 42), (162, 0, 0, 160)]:
        result = probe(rows, field)
        print(*result)
        require(result == expected, "unexpected sweep result")
        if len(rows) < 162:
            rows, field = refine(rows, field)


if __name__ == "__main__":
    main()
