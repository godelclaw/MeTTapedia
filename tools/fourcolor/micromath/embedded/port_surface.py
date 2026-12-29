"""Reconstruct a triangulated sphere from the edges in the two exchange tests."""

from itertools import combinations
from readback import require


def sphere(n, edges):
    """Grow one disk, check its boundary after each move and close its last face."""
    vertices = set(range(n))
    edge = set(edges)
    require(len(edge) == len(edges) == 3*n-6 and all(0 <= i < j < n for i, j in edge), "edges")
    adjacent = [set() for _ in vertices]
    for i, j in edges:
        adjacent[i].add(j)
        adjacent[j].add(i)
    require(min(map(len, adjacent)) == 5, "minimum degree")

    faces = {t: set(combinations(t, 2)) for t in combinations(range(n), 3)
             if set(combinations(t, 2)) <= edge}
    require(len(faces) == 2*n-4, "every triangle facial")
    start = min(faces)
    used = set(start)
    rim = faces.pop(start)
    drawn = rim.copy()
    while len(faces) > 1:
        for t, sides in faces.items():
            overlap = len(rim & sides)
            if overlap in (1, 2) and len(used.intersection(t)) == overlap+1:
                if sides & drawn != sides & rim:
                    continue
                rim ^= sides
                drawn |= sides
                used.update(t)
                del faces[t]
                break
        else:
            raise ValueError("disk growth failed")
    require(next(iter(faces.values())) == rim and used == vertices and drawn == edge, "last face")

    def walk(path):
        i, j = path[0], path[-1]
        if len(path) >= 3 and j in adjacent[i]:
            require(len(path) != 4, "induced quadrilateral")
            if len(path) == 5:
                centres = set.intersection(*(adjacent[v] for v in path))
                require(any(len(adjacent[v]) == 5 for v in centres), "nontrivial pentagonal cut")
            return
        if len(path) < 5:
            for v in adjacent[j]:
                if v > i and v not in path and not adjacent[v].intersection(path[1:-1]):
                    walk(path + [v])

    for v in vertices:
        walk([v])
    print(n, "vertices,", len(edges), "edges,", 2*n-4, "triangles, short cycles checked")
    return adjacent
