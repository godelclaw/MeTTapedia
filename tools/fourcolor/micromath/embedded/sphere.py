"""Run the prefix construction on real cyclic links and recover the original labels."""

from collections import Counter
import json
from pathlib import Path
from circuit import RULES


def require(ok, message):
    if not ok:
        raise ValueError(message)


def encode(stars, root, first):
    """Check a connected oriented triangulation and name vertices in face order."""
    n = len(stars)
    require(0 <= root < n and len(stars[root]) == 5, "expected a five")
    faces = Counter()
    for i, row in enumerate(stars):
        require(len(set(row)) == len(row) in (5, 6), "link size or duplicate neighbour")
        for a, b in zip(row, row[1:] + row[:1]):
            require(0 <= a < n and i != a and i in stars[a], "edge reversal")
            back = stars[a]
            require(back[back.index(i) - 1] == b, "triangle orientation")
            faces[tuple(sorted((i, a, b)))] += 1
    require(set(faces.values()) == {3}, "three corners per face")
    require(n - sum(map(len, stars)) // 2 + len(faces) == 2, "Euler characteristic")

    ring = stars[root]
    offset = ring.index(first)
    names = [root] + ring[offset:] + ring[:offset]
    # The upper endpoint can grow during its own scan.
    for i in range(1, n):
        require(i < len(names), "disconnected")
        row = stars[names[i]]
        j = i + 1
        while j < len(names):
            if names[j] in row:
                k = row.index(names[j])
                for v in (row[k - 1], row[(k + 1) % len(row)]):
                    if v not in names:
                        names.append(v)
            j += 1
        require(set(row) <= set(names), "missed a corner")
    require(len(names) == n, "missing vertex")
    rank = {v: i for i, v in enumerate(names)}
    edges = {(i, rank[w]) for i, v in enumerate(names) for w in stars[v] if i < rank[w]}
    triangles = {tuple(sorted(rank[v] for v in f)) for f in faces}
    return names, edges, triangles


def run(n, edges, seed, schedule):
    """Return a proper prefix, including the empty prefix if a seed is invalid."""
    c = []
    for j in range(n):
        free = set(range(4)) - {c[i] for i in range(j) if (i, j) in edges}
        if j < 6:
            if int(seed[j]) not in free:
                break
            c.append(int(seed[j]))
        elif free:
            choose = min if schedule[(j - 6) % 5] == "L" else max
            c.append(choose(free))
        else:
            break
    return c


def colour(stars, root, first):
    names, edges, _ = encode(stars, root, first)
    for r, policy in enumerate(RULES, 1):
        field = run(len(names), edges, *policy)
        if len(field) == len(names):
            back = dict(zip(names, field, strict=True))
            require(
                all(back[i] != back[j] for i, row in enumerate(stars) for j in row),
                "reconstruction",
            )
            return r, [back[i] for i in range(len(names))]
    return None


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rotation", type=Path, help="JSON array of cyclic neighbour lists")
    parser.add_argument("root", type=int, help="a vertex of degree five")
    parser.add_argument("first", type=int, help="first neighbour")
    args = parser.parse_args()
    result = colour(json.loads(args.rotation.read_text()), args.root, args.first)
    if result is None:
        print("All ten schedules stopped at this rooting.")
    else:
        policy, answer = result
        print("Policy", policy, "gives", "".join(map(str, answer)))
