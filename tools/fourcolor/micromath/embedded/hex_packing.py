"""Two sphere constructions with triangles of degree five.

The first uses two poles and a central belt, the second uses opposite
comparisons on nested hexagons. No triangulation library is required.
"""
from collections import Counter
from itertools import combinations

from port_surface import sphere
from readback import require


def sphere_from_sites(edges):
    names = {}
    pairs = set()
    for x, y in edges:
        a, b = [names.setdefault(t, len(names)) for t in (x, y)]
        pairs.add((min(a, b), max(a, b)))
    return names, sphere(len(names), sorted(pairs))


def axle(n):
    """Two poles of degree 2n with a common ring of 2n sevens."""
    require(n >= 5, "distinct neighbourhoods")
    ring = [("h", i) for i in range(2*n)]
    edges = [(x, ring[i-1]) for i, x in enumerate(ring)]
    for c in range(2):
        pole = ("pole", c)
        for i in range(n):
            j = (i+1) % n
            f, v, a, b = [(t, i, c) for t in "pvab"]
            w = ("b", j, c)
            h, k, l = [ring[(2*i+c+d) % (2*n)] for d in range(3)]
            for x, near in [(f, [pole, v, ("v", j, c), a, w]), (v, [pole, h, a, b]),
                            (a, [h, k, w]), (w, [k, l])]:
                edges.extend((x, y) for y in near)
    _, graph = sphere_from_sites(edges)
    require(len(graph) == 10*n+2 and sum(len(g) >= 7 for g in graph) == 2*n+2, "poles")
    return graph


def belt(p):
    """Add one layer of three six-sided faces per row in p."""
    require(p[0] == [0]*3 and p[-1] == [1]*3, "end contacts")
    n = len(p)
    faces = []
    for r, bit in [(0, 0), (n, 1)]:
        faces.append(([(r, 0, j) for j in range(3)],
                      [(r, 1, (j+1) % 3) for j in range(3)], bit, bit))
    for r, row in enumerate(p):
        for j, bit in enumerate(row):
            h = (j+1) % 3
            faces.append(([(r, 0, j), (r, 0, h), (r+1, 0, h)],
                          [(r+1, 1, h), (r+1, 1, j), (r, 1, j)], bit, 1))
    pairs, used, edges, sides = [[], []], [[], []], [], Counter()
    for r, (a, b, private, k) in enumerate(faces):
        for s, row in enumerate([a, b]):
            pairs[s].append((row[k], row[(k+1) % 3], int(private == s)))
            used[s].extend(row)
        single, double = [a, b][private], [a, b][1-private]
        for j in range(3):
            x = ("f", r, j)
            edges.extend([(x, ("f", r, (j+1) % 3)), (x, single[j])])
            for i in range(3):
                if i != j:
                    edges.append((x, double[i]))
                    edges.append((a[j], b[i]))
                    sides[a[j], b[i]] += 1
    require(set(sides.values()) == {2}, "each side twice")
    names, graph = sphere_from_sites(edges)
    require(len(graph) == 15*n+12, "belt")
    read = {}
    for side in range(2):
        require(len(set(used[side])) == len(faces)+1 and max(Counter(used[side]).values()) == 3,
                "sparse balance")
        # A tree on each side. Propagate its arbitrary prescribed differences.
        tr = pairs[side]
        bits = {tr[0][0]: 0}
        while len(bits) < len(tr)+1:
            size = len(bits)
            for x, y, d in tr:
                if x in bits:
                    bits.setdefault(y, bits[x] ^ d)
                if y in bits:
                    bits.setdefault(x, bits[y] ^ d)
            require(len(bits) > size, "connected opposite chords")
        require(all(bits[x] ^ bits[y] == d for x, y, d in tr), "prescribed values")
        read.update({names[x]: v for x, v in bits.items()})
    return graph, read


def fill(graph, bits=None):
    """Recover the holes, palette potential and all local witnesses from the graph."""
    sites = set(range(len(graph)))
    inside = {x for x in sites if len(graph[x]) == 5}
    require(all(len(graph[x] & inside) == 2 for x in inside), "marked pair")
    hubs = {tuple(sorted({x} | (graph[x] & inside))) for x in inside}
    require(len(hubs)*3 == len(inside), "triangles")
    outside = sites - inside
    require(all(not (graph[x] & graph[y] & outside)
                for x in outside for y in graph[x] & outside), "covered")
    forks, tiles = set(), []
    for tri in sorted(hubs):
        single, double = [], []
        for x, y, z in [tri, tri[1:]+tri[:1], tri[2:]+tri[:2]]:
            require(y in graph[x] and z in graph[x], "triangle")
            a, = outside & graph[x] - graph[y] - graph[z]
            i, = outside & graph[y] & graph[z]
            single.append(a)
            double.append(i)
        forks.update(double)
        tiles.append((tri, single, double))
    mixed = sum(0 < len(set(a) & forks) < 3 for _, a, _ in tiles)
    if bits is None:
        require(mixed == len(tiles), "local fork test")
        bits = {x: int(x in forks) for x in outside}
    else:
        require(mixed != len(tiles), "second case must escape the fork test")
    require(bits.keys() == outside, "one assignment")
    level, todo = {0: 0}, [0]
    while todo:
        x = todo.pop()
        for y in graph[x]:
            cross = (x in inside or y in inside) and graph[x] & graph[y] & inside
            q = level[x] ^ int(not cross)
            if y not in level:
                level[y] = q
                todo.append(y)
            require(level[y] == q, "binary potential")
    colour = {x: 2*level[x] + bits[x] for x in outside}
    for tri, a, b in tiles:
        for i, j in combinations(range(3), 2):
            if bits[a[i]] != bits[a[j]] and bits[b[i]] == bits[b[j]]:
                colour[tri[i]], colour[tri[j]] = colour[a[i]] ^ 1, colour[a[j]] ^ 1
                colour[tri[3-i-j]] = colour[b[i]] ^ 1
                break
        else:
            raise ValueError("no opposite comparison")
    require(colour.keys() == sites and all(0 <= colour[x] < 4 and colour[x] != colour[y]
                for x in sites for y in graph[x]), "all colours and all edges")
    print(len(tiles), "holes,", mixed, "pass the local test,",
          sum(len(t) >= 7 for t in graph), "large vertices, one complete colouring")


if __name__ == "__main__":
    fill(axle(5))
    fill(axle(8))
    fill(*belt([[0]*3, [1]*3, [0]*3, [1]*3]))
    fill(*belt([[0]*3, [1, 0, 1], [1, 0, 0], [1, 1, 0], [0, 0, 1], [1]*3]))
