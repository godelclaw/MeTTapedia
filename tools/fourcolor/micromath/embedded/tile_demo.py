"""Construct joint colourings for spherical tilings by pentagon triples.

NetworkX supplies an ordinary matching. The final check uses only
the colours and the edges of the original triangulation.
"""

from collections import defaultdict
from itertools import combinations

import networkx as nx

from hex_packing import axle, belt, sphere_from_sites
from readback import require


def inflate(base):
    """Place a shared site on each edge and a triangle in each face."""
    triples = [t for t in combinations(base, 3) if all(base.has_edge(*e)
                                                      for e in combinations(t, 2))]
    require(len(triples) == 2*len(base)-4, "all triangles facial")
    edge = []
    for i, f in enumerate(triples):
        tri = [(i, u) for u in f]
        edge.extend(combinations(tri, 2))
        for x, u in zip(tri, f):
            edge.append((x, u))
            for v in f:
                if v != u:
                    m = frozenset([u, v])
                    edge.extend([(u, m), (x, m)])
    return sphere_from_sites(edge)[1]


def charts(graph):
    marks = {x for x, row in enumerate(graph) if len(row) == 5}
    tiles = {tuple(sorted({x} | (graph[x] & marks))) for x in marks}
    outside = set(range(len(graph))) - marks
    require(len(tiles)*3 == len(marks) and len(tiles)*5+2 == len(graph), "tile count")
    level = {min(outside): 0}
    todo = list(level)
    while todo:
        x = todo.pop()
        for y in graph[x] & outside:
            if y not in level:
                level[y] = 1-level[x]
                todo.append(y)
            require(level[x] != level[y], "edge alternates")
    require(level.keys() == outside, "outside connected")
    rows = ([], [])
    private = []
    for t in sorted(tiles):
        single, double = [], []
        for x, y, z in (t, t[1:]+t[:1], t[2:]+t[:2]):
            require(graph[x] & marks == {y, z}, "disjoint triangles")
            a, = outside & graph[x] - graph[y] - graph[z]
            i, = outside & graph[y] & graph[z]
            single.append(a)
            double.append(i)
        u = level[single[0]]
        for k, side in ((u, single), (1-u, double)):
            require(len(set(side)) == 3 and all(level[x] == k for x in side), "palette")
            rows[k].append(side)
        private.append(u)
    return rows, private, sorted(tiles), level


def integrate(rows, opposite):
    """A bit at position r describes the other two corners."""
    edges = defaultdict(list)
    for row, diff in zip(rows, opposite, strict=True):
        for r in range(3):
            x, y = row[r-1], row[r-2]
            edges[x].append((y, diff[r]))
            edges[y].append((x, diff[r]))
    field = {min(edges): 0}
    todo = list(field)
    while todo:
        x = todo.pop()
        for y, t in edges[x]:
            if y not in field:
                field[y] = field[x] ^ t
                todo.append(y)
            require(field[y] ^ field[x] == t, "consistent differences")
    require(field.keys() == edges.keys(), "connected corners")
    return field


def varied(rows, other):
    """Refine a hexagon into one centre and three wings."""
    ports = defaultdict(list)
    net = nx.Graph()
    for i, (a, b) in enumerate(zip(rows, other, strict=True)):
        for r in range(3):
            net.add_edge((i, 3), (i, r))
            for u in [a[r-1], a[r-2]]:
                ports[u, b[r]].append((i, r))
    for e, f in ports.values():
        require(e != f, "distinct wings")
        net.add_edge(e, f)
    perfect = nx.max_weight_matching(net, maxcardinality=True)
    require(2*len(perfect) == len(net), "all cells matched")
    mate = {x: y for e in perfect for x, y in (e, e[::-1])}
    return integrate(rows, [[int(mate[i, 3] != (i, r)) for r in range(3)]
                            for i in range(len(rows))])


def gap(field, row, r):
    return field[row[r-1]] ^ field[row[r-2]]


def split(rows, k, i):
    """Delete edge i, returning a cut or a path of *edge indices*."""
    near = defaultdict(list)
    for j, r in enumerate(k):
        if j != i:
            u, v = rows[j][r-1], rows[j][r-2]
            near[u].append((v, j))
            near[v].append((u, j))
    start, end = rows[i][k[i]-1], rows[i][k[i]-2]
    back = {start: None}
    todo = list(back)
    while todo:
        x = todo.pop()
        for y, j in near[x]:
            if y not in back:
                back[y] = (x, j)
                todo.append(y)
    if end not in back:
        return set(back), None
    cycle = {i}
    while end != start:
        end, e = back[end]
        cycle.add(e)
    return None, cycle


def resolve(rows, requests):
    a, b = rows
    u, v = requests
    x, y = varied(a, b), varied(b, a)
    left, k = [[next(r for r in range(3) if gap(f, row, r) == d)
                for row, d in zip(sheet, target, strict=True)]
               for sheet, target, f in ((a, u, x), (b, v, y))]
    moves = []
    while True:
        for i, r in enumerate(left):
            if k[i] == r:
                continue
            _, cycle = split(a, k, i)
            if cycle:
                # The dual change preserves every selected right comparison.
                if gap(y, b[i], r) != v[i]:
                    edit = integrate(b, [[int(j in cycle and s != t) for s in range(3)]
                                         for j, t in enumerate(k)])
                    for z in y:
                        y[z] ^= edit[z]
                    moves.append(("cycle", len(cycle)))
                k[i] = r
                break
        else:
            break
    for i, r in enumerate(k):
        if gap(x, a[i], r) != u[i]:
            cut, _ = split(a, k, i)
            require(cut, "remaining disagreement is a bridge")
            for z in cut:
                x[z] ^= 1
            moves.append(("cut", len(cut)))
    require(all(gap(f, row, r) == d for field, targets, f in ((a, u, x), (b, v, y))
                for row, d, r in zip(field, targets, k, strict=True)), "joint solution")
    return k, {**x, **y}, moves


def run(graph):
    rows, private, tiles, level = charts(graph)
    # Request a difference at the two private sites and equality at the
    # corresponding shared sites. The private palette varies with the tile.
    requests = ([1-u for u in private], private)
    index, field, moves = resolve(rows, requests)
    colour = {x: 2*u + field[x] for x, u in level.items()}
    for i, t in enumerate(tiles):
        r, u = index[i], private[i]
        colour[t[r]] = 1 ^ colour[rows[1-u][i][r-1]]
        for j in (r-1, r-2):
            colour[t[j]] = 1 ^ colour[rows[u][i][j]]
    require(set(colour) == set(range(len(graph))) and all(
        colour[x] in range(4) and all(colour[y] != colour[x] for y in row)
        for x, row in enumerate(graph)), "complete colouring")
    print(len(graph), "vertices,", len(tiles), "tiles,",
          *(sum(b == k for b in level.values()) for k in range(2)), "sites,",
          *(sum(m == kind for m, _ in moves) for kind in ("cycle", "cut")), "cycle and cut edits")
    return colour


if __name__ == "__main__":
    run(inflate(nx.icosahedral_graph()))
    run(axle(8))
    run(belt([[0]*3, [1, 0, 1], [1, 0, 0], [1, 1, 0], [0, 0, 1], [1]*3])[0])
