"""An unbounded construction with triangular islands at degree-five vertices."""

from collections import Counter, defaultdict
from itertools import permutations

from readback import require


def rotations(t):
    x, y, z = t
    return (t, (y, z, x), (z, x, y))


def tetrahedron():
    return [(0, 1, 2), (0, 3, 1), (0, 2, 3), (3, 2, 1)]


def stellate(faces):
    start = max(max(t) for t in faces) + 1
    return [(x, y, v) for v, face in enumerate(faces, start) for x, y, _ in rotations(face)]


def grid(faces):
    """Trisect each edge once, with a different centre in each old face."""
    mark = {}
    start = max(max(t) for t in faces) + 1
    for face in faces:
        for i, j in permutations(face, 2):
            mark.setdefault((i, j), start + len(mark))
    for k, face in enumerate(faces, start + len(mark)):
        for i, j, other in rotations(face):
            u, v, w = mark[i, j], mark[j, i], mark[i, other]
            yield i, u, w
            yield w, u, k
            yield u, v, k


def close(faces):
    """Remove the old vertices of degree three and add the faces on their links."""
    degree = Counter(t[0] for face in faces for t in rotations(face))
    corners = defaultdict(dict)
    for face in faces:
        gone = [(x, y, z) for x, y, z in rotations(face) if degree[x] == 3]
        if not gone:
            yield face
        else:
            require(len(gone) == 1, "intersecting deletions")
            x, y, z = gone[0]
            corners[x][y] = z
    for ring in corners.values():
        u = min(ring)
        yield u, ring[u], ring[ring[u]]


def sphere(faces):
    """Check all vertex links and construct the third corner on every oriented edge."""
    opp, links = {}, defaultdict(set)
    for face in faces:
        require(len(set(face)) == 3, "degenerate triangle")
        for a, b, t in rotations(face):
            require((a, b) not in opp, "repeated dart")
            opp[a, b] = t
            links[a].add(b)
    require(2*len(links) - len(opp) + 2*len(faces) == 4, "Euler")
    for a, ring in links.items():
        seen = set()
        b = min(ring)
        while b not in seen:
            seen.add(b)
            b = opp[b, a]
        require(seen == ring and b == min(ring), "one link cycle")
        for b in ring:
            require(links[a] & links[b] == {opp[a, b], opp[b, a]}, "nonfacial triangle")
    return opp, links


def effect(w):
    sign, pos = 1, 0
    for b in w:
        pos += sign
        if b:
            sign = -sign
    return sign, pos % 3


def propagate(opp, bit, start, frame):
    paint = dict(zip(start, frame, strict=True))
    todo, seen = list(rotations(start)), set()
    while todo:
        a, b, c = todo.pop()
        if (a, b) in seen:
            continue
        seen.add((a, b))
        require(opp[a, b] == c, "wrong triangle")
        u, v, w = paint[a], paint[b], paint[c]
        require(len({u, v, w}) == 3, "improper triangle")
        d = opp[b, a]
        ink = w if bit[a, b] else 6 - u - v - w
        require(paint.setdefault(d, ink) == ink, "two different arrivals at one vertex")
        todo.extend(rotations((b, a, d)))
    require(seen == set(opp), "disconnected map")
    require(all(paint[a] != paint[b] for a, b in opp), "failed edge")
    return paint


def example(t):
    base = tetrahedron()
    for _ in range(t):
        base = stellate(base)
    faces = list(close(list(grid(base))))
    opp, links = sphere(faces)
    require(min(map(len, links.values())) == 5, "minimum degree")
    require(all(len(s) % 3 != 1 for s in links.values()), "residues")
    selected = {v for v, s in links.items() if len(s) % 3 == 2}
    triples = [u for u in faces if selected.issuperset(u)]
    require(Counter(v for tri in triples for v in tri) == Counter(selected), "islands")
    bit = {(a, b): a in selected and b in selected and
           ((opp[a, b] in selected) != (opp[b, a] in selected)) for a, b in opp}
    for v, nb in links.items():
        w, u = [], min(nb)
        for _ in nb:
            w.append(bit[v, u])
            u = opp[u, v]
        require(effect(w) == (1, 0), "invalid star")
    for frame in permutations(range(4), 3):
        p = propagate(opp, bit, faces[0], frame)
        require(len(p) == len(links), "missing vertex")
    free = sum(selected.isdisjoint(u) for u in faces)
    high = sum(len(n) > 6 for n in links.values())
    bridges = sum(b in selected and not bit[a, b] for a in selected for b in links[a]) // 2
    print(f"{len(links)} vertices, {high} high, {len(triples)} triples, "
          f"{bridges} edges joining triples, {free} free triangles, 24 frames")


if __name__ == "__main__":
    example(0)
    example(4)
