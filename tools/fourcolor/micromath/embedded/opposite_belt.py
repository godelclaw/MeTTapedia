"""Two trees of opposite comparisons on spheres with ordinary triangles."""

from collections import Counter

from hex_packing import sphere_from_sites
from readback import require


def chambers(n):
    rows = "L" + "OP"*n + "R"
    end = len(rows)
    for r, k, bit in [(0, "L", 0), (end, "R", 1)]:
        yield ([(r, 0, j) for j in range(3)], [(r, 1, (j+1) % 3) for j in range(3)],
               k, bit)
    for r, k in enumerate(rows):
        for j in range(3):
            h = (j+1) % 3
            yield ([(r, 0, j), (r, 0, h), (r+1, 0, h)],
                   [(r+1, 1, h), (r+1, 1, j), (r, 1, j)], k, 1)


def centres(t):
    return [(-1, t, j) for j in range(3)]


def geometry(faces):
    edges, sides = set(), Counter()

    def join(x, y):
        edges.add((min(x, y), max(x, y)))

    for t, (a, b, k, i) in enumerate(faces):
        for u in range(3):
            for v in range(3):
                if u != v:
                    sides[a[u], b[v]] += 1
                    join(a[u], b[v])
        if k == "O":
            # Two ears, then a diagonal across the remaining square.
            join(a[1], a[2])
            join(b[1], b[2])
            join(a[1], b[1])
        elif k == "P":
            # Both comparisons are incident with the root at 2.
            x, y, _ = centres(t)
            join(x, y)
            for u in [a[2], b[2], a[0], b[1]]:
                join(x, u)
            for v in [b[2], a[2], b[0], a[1]]:
                join(y, v)
        else:
            single, double = (a, b) if k == "L" else (b, a)
            tri = centres(t)
            for j, p in enumerate(tri):
                for v in [tri[j-1], single[j], double[j-1], double[(j+1) % 3]]:
                    join(p, v)
    require(set(sides.values()) == {2}, "each side twice")
    names, graph = sphere_from_sites(sorted(edges))
    return graph, names


def tree(faces, choices, side):
    values = {}
    constraints = []
    for (a, b, k, _), i in zip(faces, choices, strict=True):
        row = (a, b)[side]
        expected = int(k == "O" or k == "LR"[side])
        constraints.append((row[i], row[(i+1) % 3], expected))
    todo = [constraints[0][0]]
    values[todo[0]] = 0
    while todo:
        here = todo.pop()
        for x, y, parity in constraints:
            if x == here or y == here:
                other = y if x == here else x
                bit = values[here] ^ parity
                if other not in values:
                    values[other] = bit
                    todo.append(other)
                require(values[other] == bit, "consistent edge values")
    require(len(values) == len(constraints)+1, "spanning tree")
    return values


def run(n):
    require(n >= 1, "at least one regular band")
    faces = list(chambers(n))
    graph, names = geometry(faces)
    require(len(graph) == 18*n+42, "size")
    left = [i for a, b, k, i in faces]
    right = [(i+1) % 3 if k != "O" else i for a, b, k, i in faces]
    if (n+2) % 3 == 1:
        right[1] = 0
    first = tree(faces, left, 0)
    second = tree(faces, right, 1)
    # The unmodified proposals can fail to agree at many holes.
    misses = conflicts = 0
    for a, b, k, i in faces:
        if k == "O":
            continue
        tests = []
        for values, row, tag in [(first, a, "L"), (second, b, "R")]:
            tests.append({j for j in ([1, 2] if k == "P" else range(3))
                          if values[row[j]] ^ values[row[(j+1) % 3]] == int(tag == k)})
        require(all(tests), "both plans")
        misses += i not in tests[1]
        conflicts += int(not tests[0] & tests[1])
    require(sum(x != y for x, y in zip(left, right, strict=True)) == 3*n+8,
            "different selections at every opening")
    # Transfer to the first tree. Its opposite edges again form a tree.
    second = tree(faces, left, 1)
    paint = {x: 2*x[1] + bit for x, bit in (first | second).items()}
    for t, (a, b, k, i) in enumerate(faces):
        if k == "O":
            continue
        tri = centres(t)
        if k == "P":
            paint[tri[0]] = paint[b[2]] ^ 1
            paint[tri[1]] = paint[a[2]] ^ 1
        else:
            single, double = (a, b) if k == "L" else (b, a)
            j = (i+1) % 3
            paint[tri[i]], paint[tri[j]] = paint[single[i]] ^ 1, paint[single[j]] ^ 1
            paint[tri[3-i-j]] = paint[double[i]] ^ 1
    require(names.keys() == paint.keys(), "complete colouring")
    result = {names[x]: v for x, v in paint.items()}
    require(all(result[x] in range(4) and all(result[x] != result[y] for y in row)
                for x, row in enumerate(graph)), "proper on every edge")
    print(3*n+8, "openings,", misses, "missed comparisons,", conflicts,
          "disjoint requests,", sum(len(row) >= 7 for row in graph), "large vertices")


if __name__ == "__main__":
    run(1)
    run(5)
