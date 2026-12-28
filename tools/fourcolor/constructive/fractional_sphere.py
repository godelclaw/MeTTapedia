"""An unbounded family of spherical double covers without two-region covers.

Run with an optional nonnegative number of extra layers per tetrahedral face.
The executable checks one instance at a time. The induction in the guide
explains why additional layers do not change the cover.
"""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from itertools import combinations, count, islice


def require(test, message):
    if not test:
        raise ValueError(message)


def sphere(layers):
    """Expand a tetrahedron keeping edges 01 and 23."""
    require(layers >= 0, "negative layer count")
    names = count(4)
    faces, opposite = [], {}

    def ring(size):
        return list(islice(names, size))

    def fill(rim, steps):
        """One triangle per outer edge, then advance on the inner ring."""
        require(len(steps) == len(rim), "step count")
        inner = ring(sum(steps))
        t = 0
        for i, d in enumerate(steps):
            u, v = rim[i-1], rim[i]
            faces.append((u, v, inner[t]))
            for _ in range(d):
                q = (t+1) % len(inner)
                faces.append((v, inner[q], inner[t]))
                t = q
        return inner

    for a, b, c in ((0, 1, 2), (1, 0, 3), (2, 3, 0), (3, 2, 1)):
        x, y, z = ring(3)
        faces.append((a, b, x))
        for u, v, w in ((b, c, y), (c, a, z)):
            if (v, u) in opposite:
                q = opposite.pop((v, u))
                faces.extend(((u, q, w), (v, w, q)))
            else:
                opposite[u, v] = w
        rim = fill([x, b, y, c, z, a], [4, 1, 3, 1, 3, 1])
        for _ in range(layers):
            rim = fill(rim, [1]*13)
        rim = fill(rim, [int(i not in (0, 4, 8)) for i in range(13)])
        rim = fill(rim, [int(i not in (0, 3, 6, 8)) for i in range(10)])
        [end] = ring(1)
        for i, v in enumerate(rim):
            faces.append((rim[i-1], v, end))
    require(not opposite, "unpaired side")
    return faces


def triangulation(faces):
    """Oriented simple sphere with one link cycle at every vertex."""
    turn = defaultdict(dict)
    for f in faces:
        require(len(set(f)) == 3, "degenerate triangle")
        for i, v in enumerate(f):
            u, w = f[i-1], f[(i+1) % 3]
            require(u not in turn[v], "repeated directed edge")
            turn[v][u] = w
    g = {v: set(row) for v, row in turn.items()}
    for v, row in turn.items():
        require(set(row.values()) == g[v], "edge without reverse")
        start = u = next(iter(row))
        seen = set()
        while u not in seen:
            seen.add(u)
            u = row[u]
        require(u == start and seen == g[v], "disconnected link")
    reached, stack = set(), [0]
    while stack:
        u = stack.pop()
        if u not in reached:
            reached.add(u)
            stack.extend(g[u] - reached)
    require(reached == set(g) and 2*len(g) - len(faces) == 4, "sphere test")
    return g


def inspect(layers):
    g = triangulation(sphere(layers))
    degrees = Counter(map(len, g.values()))
    require(degrees == {5: 52, 6: 68 + 52*layers, 7: 12, 13: 4}, "degree counts")
    marks = {v for v in g if len(g[v]) >= 7}
    hits = {v: marks & ({v} | g[v]) for v in g}
    require(all(sum(x in hits[i] for i in range(4)) == 2 for x in marks), "double cover")
    # Two equal hit sets fare no better than one. Zero-hit centres are irrelevant.
    sets = {frozenset(h) for h in hits.values() if h}
    one = min(len(marks-h) for h in sets)
    two = min(len(marks-h-k) for h, k in combinations(sets, 2))
    require((one, two) == (8, 2), "ordinary cover")
    print(f"{len(g)} vertices, {len(marks)} marked, four double-cover centres")
    print(f"Minimum missed by one centre {one}, by two centres {two}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("layers", type=int, nargs="?", default=0)
    inspect(parser.parse_args().layers)
