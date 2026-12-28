"""Six simultaneous contacts can coexist with a two-switch escape.

Reconstruct a triangulated sphere, delete its central three pentagons
and work with whole two-colour components on the same exterior.
Run with ordinary Python 3, with assertions enabled.
"""

from collections import Counter
from itertools import combinations, permutations


FIRST = (("23", "21303"), ("11111", "03212"), ("11110", "3210"),
         ("1110", "203"), ("110", "13"))
SECOND = FIRST[:2] + (("11201", "12103"), ("10110", "203"))


def build(layers=FIRST, cap="2"):
    # A span h sweeps h edges on the new cycle at one old vertex.
    # The last vertex of a sweep is the first of the next sweep.
    faces = []
    ring = list(range(6))
    colours = "01" * 3
    for spans, block in layers:
        spans = list(map(int, spans)) * 3
        assert len(spans) == len(ring) and sum(spans) == 3 * len(block)
        start = len(colours)
        colours += block * 3
        new = list(range(start, len(colours)))
        p = 0
        for i, h in enumerate(spans):
            faces.append((ring[i - 1], ring[i], new[p % len(new)]))
            for _ in range(h):
                faces.append((ring[i], new[p % len(new)], new[(p + 1) % len(new)]))
                p += 1
        ring = new
    pole = len(colours)
    colours += cap
    for i, v in enumerate(ring):
        faces.append((ring[i - 1], v, pole))
    inner = tuple(range(pole + 1, pole + 4))
    faces.append(inner)
    for i, v in enumerate(inner):
        l, m, r = 2 * i, 2 * i + 1, (2 * i + 2) % 6
        faces.extend(((inner[i - 1], v, l), (v, l, m), (v, m, r)))
    return faces, tuple(map(int, colours))


def reach(g, start, allowed):
    seen = {start}
    todo = [start]
    while todo:
        for v in g[todo.pop()]:
            if v in allowed and v not in seen:
                todo.append(v)
                seen.add(v)
    return seen


def check_sphere(faces, degrees):
    # Closed, connected simplicial surface with one circle at each link.
    assert len(set(map(frozenset, faces))) == len(faces)
    edges = Counter()
    for f in faces:
        assert len(set(f)) == 3
        edges.update(combinations(sorted(f), 2))
    assert set(edges.values()) == {2}
    g = {v: set() for e in edges for v in e}
    for x, y in edges:
        g[x].add(y)
        g[y].add(x)
    n = sum(degrees.values())
    assert set(g) == reach(g, 0, g) == set(range(n))
    assert len(g) - len(edges) + len(faces) == 2
    for v in g:
        link = {x: set() for x in g[v]}
        for f in faces:
            if v in f:
                x, y = sorted(set(f) - {v})
                link[x].add(y)
                link[y].add(x)
        assert all(len(s) == 2 for s in link.values())
        assert reach(link, min(link), link) == set(link)
    assert [len(g[v]) for v in range(6)] == [7] * 6
    assert [len(g[v]) for v in range(n-3, n)] == [5] * 3
    assert Counter(map(len, g.values())) == degrees
    return g


def check_separators(g):
    # Enumerate simple cycles of length at most five, including chorded ones.
    def visit(path):
        start, last = path[0], path[-1]
        if len(path) >= 3 and start in g[last] and path[1] < last:
            rest = set(g).difference(path)
            sizes = []
            while rest:
                part = reach(g, min(rest), rest)
                rest -= part
                sizes.append(len(part))
            if len(sizes) > 1:
                assert len(path) == 5 and sorted(sizes) == [1, len(g) - 6]
        if len(path) < 5:
            for v in g[last]:
                if v > start and v not in path:
                    visit(path + [v])
    for v in g:
        visit([v])


def proper(g, c):
    return all(c[x] != c[y] for x in g for y in g[x])


def component(g, c, seed, other):
    assert c[seed] != other
    return reach(g, seed, {x for x in g if c[x] in (c[seed], other)})


def switch(g, c, seed, other):
    part = component(g, c, seed, other)
    delta = c[seed] ^ other
    d = tuple(u ^ delta if v in part else u for v, u in enumerate(c))
    assert proper(g, d)
    return d, part


def contacts(g, c):
    assert c[:6] == (0, 1) * 3
    corners = {0, 2, 4}
    for a, b in ((2, 3), (3, 2)):
        assert {1, 3, 5} <= component(g, c, 1, b)
        contacts = set()
        for i in corners:
            d, left = switch(g, c, i, a)
            assert left & corners == {i}
            j, k = sorted(corners - {i})
            assert k in component(g, d, j, b)
            for t in (j, k):
                right = component(g, c, t, b)
                edges = {(x, y) for x in left if c[x] == a
                         for y in g[x] & right if c[y] == b}
                assert edges
                contacts.add(min(edges))
        assert len(contacts) == 6


def fills(c):
    return [p for p in permutations(range(4), 3)
            if all(p[j] != c[(2 * j + k) % 6] for j in range(3) for k in range(3))]


def moves(g, c):
    for a, b in combinations(range(4), 2):
        rest = {v for v in g if c[v] in (a, b)}
        while rest:
            v = min(rest)
            d, part = switch(g, c, v, b if c[v] == a else a)
            rest -= part
            yield d


def reroute():
    # Retriangulate four quadrilaterals without changing the boundary.
    faces, c = build(SECOND, "1")
    for x, y, v, w in ((23, 38, 39, 22), (28, 45, 44, 29),
                       (51, 60, 59, 52), (54, 60, 55, 53)):
        old = [f for f in faces if x in f and y in f]
        assert {frozenset(f) for f in old} == {frozenset((x, y, u)) for u in (v, w)}
        assert not any(v in f and w in f for f in faces)
        for f in old:
            faces.remove(f)
        faces.extend(((v, w, x), (v, w, y)))
    sphere = check_sphere(faces, {5: 23, 6: 30, 7: 11})
    check_separators(sphere)
    g = {v: sphere[v].intersection(range(61)) for v in range(61)}
    assert proper(g, c) and not fills(c)
    contacts(g, c)
    renamed = tuple(x ^ 1 if x >= 2 else x for x in c)

    def test(d):
        assert not fills(d)
        if d[:6] == c[:6]:
            assert d in (c, renamed)

    for d in moves(g, c):
        test(d)
        for e in moves(g, d):
            test(e)

    # A new equality pattern with the identical alternating boundary.
    d, x = switch(g, c, 4, 3)
    e, y = switch(g, d, 14, 2)
    f, z = switch(g, e, 4, 0)
    assert (len(x), len(y), len(z)) == (18, 8, 22)
    assert d[:6] == e[:6] == (0, 1, 0, 1, 3, 1)
    assert f[:6] == c[:6] and c[14] == c[0] and f[14] != f[0]

    # A different three-switch route from the same start fills directly.
    d, _ = switch(g, c, 0, 2)
    e, _ = switch(g, d, 2, 3)
    f, _ = switch(g, e, 1, 0)
    assert f[:6] == (2, 0, 3, 1, 3, 1)
    assert (1, 2, 0) in fills(f) and proper(sphere, f + (1, 2, 0))
    print("64 vertices, shortest inequivalent return and shortest fill both use three switches")
    return g, c


def replay():
    if not __debug__:
        raise RuntimeError("Enable assertions for the replay")
    faces, c = build()
    sphere = check_sphere(faces, {5: 24, 6: 31, 7: 12})
    check_separators(sphere)
    g = {v: sphere[v].intersection(range(64)) for v in range(64)}
    assert proper(g, c) and not fills(c)
    contacts(g, c)
    for d in moves(g, c):
        assert not fills(d)
    d, pole = switch(g, c, 63, 0)
    assert pole == {63} and d[:6] == c[:6]
    assert 3 in component(g, c, 1, 2) and 3 not in component(g, d, 1, 2)
    e, strand = switch(g, d, 1, 2)
    assert len(strand) == 10 and e[:6] == (0, 2, 0, 1, 0, 1)
    assert (1, 2, 3) in fills(e) and proper(sphere, e + (1, 2, 3))
    print("67 vertices, six contacts, shortest escape uses two switches")


if __name__ == "__main__":
    replay()
    reroute()
