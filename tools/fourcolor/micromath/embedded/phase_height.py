"""Ten routed paths and six protected contacts on a pair of growing caps."""

from itertools import pairwise

import networkx as nx

from augment import check, edge, geometry, short_separators
from four_port import Opening


def vertex(n, a, k, j):
    return 4*(a*n*(n+1)+k*(k-1)) + j % (8*k)


def sphere(n):
    check(n >= 3)
    g = nx.Graph()
    paint = {}
    coord = {}
    marks = set()

    def put(x, y, colour, mark=False):
        e = edge(x, y)
        check(e not in paint)
        g.add_edge(x, y)
        paint[e] = colour
        if mark:
            marks.add(e)

    def point(a, k, j):
        return vertex(n, a, k, j)

    for a in range(2):
        put(point(a, 1, 0), point(a, 1, 4), 1, True)
        for k in range(1, n+1):
            # Two identical half rings. One exceptional wire per half.
            up = [4*k*t+i for t in (0, 1)
                  for i in [1, *range(2, 2*k+1, 2), *range(2*k+1, 4*k, 2)]]
            for j in range(8*k):
                i = point(a, k, j)
                put(i, point(a, k, j+1), 2+j % 2)
                side, slot = divmod((j-a) % (8*k), 4*k)
                x, y = [max(1-k, min(k, slot-b*k)) for b in (1, 3)]
                z = (1-2*a)*(2*(n-k)+int(j not in up))
                coord[i] = (1-x, 1-y, z) if side else (x, y, z)
            if k < n:
                for j in up:
                    t, r = divmod(j, 4*k)
                    delta = -1 if r == 1 else 1 if r <= 2*k else 3
                    put(point(a, k, j), point(a, k+1, j+4*t+delta), 1)

    for j, r in pairwise(up+up[:1]):
        put(point(0, n, j), point(1, n, r), 1, j % (4*n) in (1, 2*n))
    check(len(g) == 8*n*(n+1) and len(marks) == 6)
    check(all({paint[edge(i, j)] for j in g[i]} == {1, 2, 3} for i in g))
    dual = geometry(g)
    check(set(dict(dual.degree()).values()) == {5, 6})
    check(short_separators(g, dual) == {(5, (5, len(g)-5)): 12})
    check({d["primal"] for i, j, d in dual.edges(data=True)
           if len(dual[i]) == len(dual[j]) == 5} == marks)
    for i in dual:
        check(len(dual[i])+sum(d["primal"] in marks for d in dual[i].values()) == 6)
    return g, marks, paint, coord


def roads(n):
    for t in (0, 1):
        def at(a, k, j):
            return vertex(n, a, k, 4*k*t+j)

        for a in (0, 1):
            yield [at(a, n, j) for j in range(1+a, 2*n+a+1)]
        yield [at(0, k, j) for k in range(1, n+1) for j in (0, 1)]
        yield ([at(0, k, j) for k in range(1, n+1)
                for j in ((0, -1) if k == 1 else (-2, -1))] +
               [at(1, n, j) for j in (1, 2)])
        yield [at(1, k, 2*k+j) for k in range(n, 0, -1) for j in (1, 2)]


def land(n, g, marks):
    pins = {v for e in marks for v in e}
    check(len(pins) == 12)
    taken = set(marks)
    paths = list(roads(n))
    check(len(paths) == 10)
    for p in paths:
        check(len(p) % 2 == 0 and p[0] in pins and p[-1] in pins)
        for i, j in pairwise(p):
            check(g.has_edge(i, j) and edge(i, j) not in taken)
            taken.add(edge(i, j))

    # Obtain a fresh matching. No reference to the original colouring.
    b = g.copy()
    b.remove_edges_from(marks)
    sign = nx.bipartite.color(b)
    check(all(sign[i] == sign[j] for i, j in marks))
    check(sum(sign[i] for i in pins) == 6)
    b.remove_nodes_from(pins)
    mates = nx.bipartite.maximum_matching(b, top_nodes={i for i in b if sign[i]})
    red = marks | {edge(i, j) for i, j in mates.items()}
    check(nx.is_perfect_matching(g, red))
    rest = g.copy()
    rest.remove_edges_from(red)
    field = dict.fromkeys(red, 1)
    for cycle in nx.cycle_basis(rest):
        check(len(cycle) % 2 == 0)
        for h, (i, j) in enumerate(pairwise(cycle+cycle[:1])):
            check(sign[i] != sign[j])
            field[edge(i, j)] = 2+h % 2
    check(all({field[edge(i, j)] for j in g[i]} == {1, 2, 3} for i in g))
    return sign


def distance(p, q):
    return max(abs(x-y) for x, y in zip(p, q, strict=True))


def exchange(n, op, paint):
    # Starting with the explicit ring colouring, construct the equal
    # arms in reverse. Then check each forward switch on separate leaves.
    root = 4*n*(n+1)
    rim = 4*n*(n-1)
    if op.mark == (0, 4):
        recipe = [(fixed, (0, 1)) for fixed in (1, 2, 3)]
    else:
        first = root if op.mark[0] == root else rim
        recipe = [(1, (first, first+1)), (3, (0, 1)), (1, (0, 4))]
    target = bytes(paint[e] for e in op.edges)
    check(op.verify(target))
    t = target
    switches = []
    for fixed, start in recipe:
        part, = [c for c in op.physical(t, fixed) if op.index[start] in c]
        t = op.replay(t, fixed, part)
        switches.append((fixed, part))
    check(len(set(op.word(t))) == 1)
    for c in {1, 2, 3} - set(op.word(t)):
        m = {e for e, v in zip(op.edges, t, strict=True) if v == c}
        check(nx.is_perfect_matching(op.g, m | {op.mark}))
    for fixed, part in reversed(switches):
        check(part - {min(part)} not in op.physical(t, fixed))
        t = op.replay(t, fixed, part)
    check(t == target and len(switches[-1][1]) >= 4*n-1)
    return len(switches[-1][1])


def replay(n):
    g, marks, paint, coord = sphere(n)
    sign = land(n, g, marks)
    check(all(distance(coord[i], coord[j]) <= 1 for i, j in g.edges()))
    first = []
    for gap in sorted(marks):
        check(min(distance(coord[i], coord[j]) for i in gap
                  for other in marks-{gap} for j in other) >= 2*n-1)
        dist = nx.multi_source_dijkstra_path_length(g, gap)
        w = {i: (1 if sign[i] == sign[gap[0]] else -1)*(1+2*max(0, 2*n-1-dist[i]))
             for i in g}
        check(all(w[i] == 4*n-1 for i in gap))
        check(all(abs(w[i]+w[j]) <= 2 for i, j in g.edges() if edge(i, j) != gap))
        first.append(exchange(n, Opening(g, gap), paint))
    print(len(g), "vertices, 10 paths, lower bound", 4*n-1, "first switches", first)


if __name__ == "__main__":
    for length in (4, 6, 8):
        replay(length)
