"""Three defects on the icosahedron. Only the displayed witnesses are checked."""

from itertools import product


def edge(x, y):
    return min(x, y), max(x, y)


def outline(cycle):
    return {edge(u, v) for u, v in zip(cycle, cycle[1:] + cycle[:1], strict=True)}


def component(edges, root):
    seen = {root}
    while True:
        add = {u for e in edges if seen.intersection(e) for u in e}
        if add <= seen:
            return seen
        seen |= add


def icosahedron():
    # Two pentagons, an annulus of ten triangles and two caps.
    triangles = []
    for i in range(5):
        a, b = 1+i, 1+(i+1) % 5
        triangles.extend([(0, a, b), (a, a+5, b), (b, a+5, b+5), (11, b+5, a+5)])
    sides = [outline(t) for t in triangles]
    edges = set.union(*sides)
    assert len(edges) == 30 and len(triangles) - len(edges) + 12 == 2
    assert len(component(edges, 0)) == 12
    dual = {}
    for e in edges:
        x, y = [i for i, t in enumerate(sides) if e in t]
        dual[e] = (x, y)
    for i in range(12):
        link = {tuple(sorted(set(t)-{i})) for t in triangles if i in t}
        ring = set.union(*(set(e) for e in link))
        assert len(link) == len(ring) == 5 and component(link, min(ring)) == ring
        assert all(sum(x in e for e in link) == 2 for x in ring)
    return edges, dual


EDGES, DUAL = icosahedron()
P = tuple(tuple(map(int, s)) for s in ("001213303012", "010232310102", "012023313102"))
OPEN = tuple(EDGES-{(0, i)} for i in (1, 2, 3))
CYCLES = [(0, 1, 2), (0, 2, 3), (0, 1, 5), (1, 2, 6), (1, 5, 10),
          (7, 8, 11), (0, 4, 5), (1, 6, 10), (3, 4, 8), (0, 2, 3, 4, 8, 7, 6, 1, 5)]


def proper(edges, p):
    return len(p) == 12 and set(p) <= set(range(4)) and all(p[x] != p[y] for x, y in edges)


def requests(fields, dirs):
    return {(x, y) for g, p, d in zip(OPEN, fields, dirs, strict=True)
            for x, y in g if p[x] ^ p[y] == d}


def parts(required):
    available = {DUAL[e] for e in EDGES-required}
    remaining = set(range(20))
    sizes = []
    while remaining:
        seen = component(available, min(remaining))
        sizes.append(len(seen))
        remaining -= seen
    return sorted(sizes)


def bit(d, x):
    return x not in (0, d)


def round_ok(g, p, q, d):
    assert proper(g, p) and proper(g, q) and d in (1, 2, 3)
    change = {x for x in range(12) if p[x] != q[x]}
    links = {(x, y) for x, y in g if p[x] ^ p[y] == d}
    assert all(p[x] ^ q[x] == d for x in change)
    while change:
        whole = component(links, min(change))
        assert whole <= change
        change -= whole


def routes(inputs, target):
    q = tuple(map(int, target))
    assert proper(EDGES, q)
    for i, p, d in inputs:
        # The second direction is always 2, including for the pair tests.
        r = []
        for x in range(12):
            u, = [a for a in range(4) if bit(d, a) == bit(d, p[x]) and bit(2, a) == bit(2, q[x])]
            r.append(u)
        round_ok(OPEN[i], p, r, d)
        round_ok(OPEN[i], r, q, 2)


def main():
    for i, p in enumerate(P):
        assert proper(OPEN[i], p) and p[0] == p[i+1]
    # Each pair reaches one full target. The target depends on the pair.
    routes([(0, P[0], 1), (1, P[1], 3)], "310202313102")
    routes([(0, P[0], 3), (2, P[2], 3)], "310102232130")
    routes([(1, P[1], 1), (2, P[2], 3)], "032121130302")
    for cycle in CYCLES:
        assert len(set(cycle)) == len(cycle) and len(cycle) % 2 and outline(cycle) <= EDGES
    triangle_count = 0
    for ds in product((1, 2, 3), repeat=3):
        required = requests(P, ds)
        assert any(outline(cycle) <= required for cycle in CYCLES)
        triangle_count += any(outline(cycle) <= required for cycle in CYCLES[:-1])
        assert any(n % 2 for n in parts(required))
    assert triangle_count == 26
    print("Three pairs meet. All 27 choices on the triple contain an odd cycle.")

    links = {e for e in OPEN[2] if P[2][e[0]] ^ P[2][e[1]] == 2}
    whole = component(links, 0)
    assert whole == {0, 2, 3, 4}
    p = tuple(a ^ (2 if i in whole else 0) for i, a in enumerate(P[2]))
    assert p[0] == p[3]
    round_ok(OPEN[2], P[2], p, 2)
    routes([(0, P[0], 1), (1, P[1], 3), (2, p, 1)], "310202313102")
    sizes = parts(requests((P[0], P[1], p), (1, 3, 1)))
    assert all(n % 2 == 0 for n in sizes)
    print("One switch, then 131 and 222. Common target 310202313102. Component sizes", sizes)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    main()
