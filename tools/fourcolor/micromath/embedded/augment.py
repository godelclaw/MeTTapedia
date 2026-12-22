"""Small spherical controls for matching exchanges. Run with Python and NetworkX."""

from collections import Counter
from itertools import combinations, pairwise, product
from pathlib import Path
import json

import networkx as nx


def check(ok):
    if not ok:
        raise ValueError("failed matching or geometry check")


def edge(x, y):
    return min(x, y), max(x, y)


def edges(p):
    return {edge(x, y) for x, y in pairwise(p)}


def remainder(g, m):
    h = g.copy()
    h.remove_edges_from(m)
    return h


def state(g, m):
    check(all(x < y and g.has_edge(x, y) for x, y in m) and nx.is_matching(g, m))
    return nx.bipartite.color(remainder(g, m))


def geometry(g):
    check(set(dict(g.degree()).values()) == {3} and nx.node_connectivity(g) == 3)
    plane, emb = nx.check_planarity(g)
    check(plane)
    emb.check_structure()
    faces, seen = {}, set()
    for u, v in emb.edges():
        if (u, v) not in seen:
            f = tuple(emb.traverse_face(u, v, seen))
            check(len(set(f)) == len(f))
            for a, b in pairwise(f + f[:1]):
                faces[a, b] = f
    d = nx.Graph()
    for x, y in g.edges():
        d.add_edge(faces[x, y], faces[y, x], primal=edge(x, y))
    check(len(d) + len(g) == g.size() + 2 and d.size() == g.size())
    return nx.convert_node_labels_to_integers(d)


def short_separators(g, d):
    """Enumerate all simple cycles of length 3..5 in the triangulation."""
    def visit(path):
        u = path[-1]
        if len(path) >= 3 and path[1] < u and d.has_edge(u, path[0]):
            cut = {d[x][y]["primal"] for x, y in pairwise(path + path[:1])}
            h = remainder(g, cut)
            sides = list(nx.connected_components(h))
            check(len(sides) == 2)
            if all(h.subgraph(c).size() >= len(c) for c in sides):
                yield len(path), tuple(sorted(map(len, sides)))
        if len(path) < 5:
            for v in d[u]:
                if v > path[0] and v not in path:
                    yield from visit(path+[v])
    return Counter(result for v in d for result in visit([v]))


def paths(g, m):
    """All simple augmenting paths, once up to reversal. No length bound."""
    mate = {x: y for e in m for x, y in (e, e[::-1])}

    def visit(p):
        for v in g[p[-1]]:
            if v in p:
                continue
            if v not in mate:
                if v > p[0]:
                    yield p+[v]
            elif mate[v] not in p:
                yield from visit(p+[v, mate[v]])

    for s in sorted(set(g)-set(mate)):
        yield from visit([s])


def exchange(g, m, *routes):
    used = set()
    result = m.copy()
    for p in routes:
        check(len(p) >= 2 and len(p) % 2 == 0 and not used.intersection(p))
        used.update(p)
        check(len(set(p)) == len(p))
        for i, (x, y) in enumerate(pairwise(p)):
            check(g.has_edge(x, y) and (edge(x, y) in m) == i % 2)
        result ^= edges(p)
    check(len(result) == len(m)+len(routes))
    q, r = state(g, m), state(g, result)
    flip = {v: q[v] ^ r[v] for v in g}
    common = remainder(g, m | result)
    check(all(len({flip[v] for v in c}) == 1 for c in nx.connected_components(common)))
    check(all((flip[x] ^ flip[y]) == (1 ^ q[x] ^ q[y]) for x, y in m-result))
    return result


def conflict(g, m, *routes):
    """Extract and verify a physical odd cycle and its inconsistent XOR sum."""
    t = m.copy()
    for p in routes:
        t ^= edges(p)
    check(nx.is_matching(g, t))
    h, q = remainder(g, t), state(g, m)
    # A cycle basis suffices because parity is linear in edge incidence.
    for c in nx.cycle_basis(h):
        if len(c) % 2:
            e = edges(c+c[:1])
            check(len(e) == len(c) and all(h.has_edge(*f) for f in e))
            check(sum(1 ^ q[x] ^ q[y] for x, y in e & m) % 2 == 1)
            return c
    raise ValueError("compatible exchange found")


def perfect(g, left):
    if not left:
        yield set()
        return
    u = min(left)
    for v in left.intersection(g[u]):
        for rest in perfect(g, left-{u, v}):
            yield rest | {edge(u, v)}


def twenty_graph():
    data = json.loads(Path(__file__).with_name("hinge_packings.json").read_text())
    rows = data["left20_22222222"]["rows"]
    p = nx.Graph((i, j) for i, row in enumerate(rows) for j in row)
    faces = sorted({tuple(sorted((i, r[k-1], r[k]))) for i, r in enumerate(rows)
                    for k in range(len(r))})
    g = nx.Graph()
    shared = {}
    for i, j in combinations(range(len(faces)), 2):
        e = tuple(sorted(set(faces[i]).intersection(faces[j])))
        if len(e) == 2:
            g.add_edge(i, j)
            shared[i, j] = e
    d = geometry(g)
    check(len(g) == 36 and nx.is_isomorphic(p, d))
    check(short_separators(g, d) == {(5, (5, 31)): 12})
    return g, p, shared


def twenty():
    g, p, shared = twenty_graph()
    odd = {v for v in p if p.degree[v] % 2}
    (selection,) = perfect(p, odd)
    check(len(odd) == 12 and len(selection) == 6)
    forced = {e for e in shared if shared[e] in selection}
    check(len(forced) == 6)
    state(g, forced)
    free = g.subgraph(set(g)-{v for e in forced for v in e})
    for x, y, z in ((8, 10, 5), (12, 27, 14), (15, 31, 18), (22, 25, 34)):
        check(set(free[x]) == set(free[y]) == {z})
    m = {(0, 1), (2, 9), (3, 4), (5, 10), (6, 17), (7, 19), (11, 24), (13, 26),
         (14, 27), (16, 30), (18, 31), (20, 32), (21, 23), (25, 34), (28, 35), (29, 33)}
    check(forced <= m and len(m) == 16)
    m = exchange(g, m, [8, 7, 19, 20, 32, 35, 28, 26, 13, 9, 2, 3, 4, 15])
    m = exchange(g, m, [12, 3, 2, 0, 1, 6, 17, 20, 19, 22])
    check(nx.is_perfect_matching(g, m))
    print("20-vertex triangulation, unique minimum parity set, free vertices 4 -> 2 -> 0")


def icosahedron():
    mid = {0: (2, 7), 1: (3, 6), 4: (2, 3), 19: (16, 18), 5: (6, 7), 8: (9, 11),
           10: (6, 9), 17: (3, 18), 12: (11, 16), 13: (9, 18), 14: (7, 11), 15: (2, 16)}
    g = nx.Graph((v, u) for v in mid for u in mid[v])
    m = {(0, 1), (4, 19), (5, 8), (10, 17), (12, 13), (14, 15)}
    g.add_edges_from(m)
    check(nx.is_isomorphic(geometry(g), nx.icosahedral_graph()))
    check(nx.is_isomorphic(nx.Graph(list(mid.values())), nx.cubical_graph()))
    cycles = [conflict(g, m, p) for p in paths(g, m)]
    check(len(cycles) == 24)
    exchange(g, m, [2, 0, 1, 6], [9, 13, 12, 16])
    print("Icosahedron, 24 single conflicts, coordinated pair succeeds")


# The skeleton is a dual output of Brinkmann and McKay's plantri 5.8
# (-ad -m5 -c5 18). The labels of the midpoint vertices are 32+i.
SKELETON = [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (3, 8), (3, 9), (4, 9), (4, 10),
    (5, 11), (5, 12), (6, 12), (6, 13), (7, 14), (7, 15), (8, 15), (8, 16), (9, 17), (10, 11), (10, 18),
    (11, 19), (12, 20), (13, 14), (13, 21), (14, 22), (15, 23), (16, 17), (16, 24), (17, 25), (18, 25),
    (18, 26), (19, 20), (19, 27), (20, 21), (21, 28), (22, 23), (22, 29), (23, 24), (24, 30), (25, 30),
    (26, 27), (26, 31), (27, 28), (28, 29), (29, 31), (30, 31)]
PAIRS = [(2, 17), (1, 16), (0, 5), (4, 13), (9, 21), (19, 31), (20, 32), (42, 22), (24, 36), (45, 26),
    (37, 40), (38, 47), (8, 3), (7, 28), (6, 14), (10, 11), (12, 33), (15, 27), (23, 25), (18, 39),
    (29, 30), (41, 43), (34, 35), (46, 44)]


def outside_cut():
    # A different numbering and maximum cut on the dodecahedron.
    # A pure cut exchange would have equal final signs on all new edges.
    g = nx.cycle_graph(20)
    g.add_edges_from([(0, 10), (1, 8), (2, 6), (3, 19), (4, 17), (5, 15),
                      (7, 14), (9, 13), (11, 18), (12, 16)])
    # The last edge of the Hamiltonian cycle is 19--0.
    d = geometry(g)
    check(nx.is_isomorphic(d, nx.icosahedral_graph()))
    m = {(0, 1), (10, 11), (3, 4), (7, 8), (14, 15), (16, 17)}
    state(g, m)
    for p in ([2, 6], [9, 13], [18, 19]):
        m = exchange(g, m, p)
    costs = Counter()
    best = None
    for target in perfect(g, set(g)):
        h = remainder(g, target)
        if not nx.is_bipartite(h):
            continue
        # Here a global sign reversal is the only freedom.
        check(nx.is_connected(h))
        r = nx.bipartite.color(h)
        cost = sum(r[x] != r[y] for x, y in target-m)
        costs[cost] += 1
        if cost == 1:
            best = target
    check(costs == {1: 4, 2: 9, 3: 6, 4: 11} and best is not None)
    t = exchange(g, m, [5, 4, 3, 2, 6, 7, 8, 9, 13, 12])
    check(nx.is_perfect_matching(g, t))
    print("Second icosahedral state, all 30 finishes require an edge off the phase cut")


def paired(g, m):
    # A cut on the unsubdivided skeleton. Each crossing edge is paired
    # to another crossing edge. Pick opposite ends with no repeated tips.
    side = {i: (2776758688 >> i) & 1 for i in range(32)}
    crossing = [side[a] != side[b] for a, b in SKELETON]
    choices = []
    for i, j in PAIRS:
        check(crossing[i] == crossing[j])
        if crossing[i]:
            choices.append([[a, 32+i, 32+j, b] for a in SKELETON[i] for b in SKELETON[j]
                            if side[a] != side[b]])
    check(len(choices) == 9)
    for routes in product(*choices):
        if len({v for path in routes for v in path}) == 4*len(routes):
            exchange(g, m, *routes)
            return
    raise ValueError("no choice of distinct endpoints")


def eighty():
    g = nx.Graph((32+i, v) for i, ends in enumerate(SKELETON) for v in ends)
    m = {edge(i+32, j+32) for i, j in PAIRS}
    g.add_edges_from(m)
    d = geometry(g)
    check(len(g) == 80 and Counter(dict(d.degree()).values()) == {5: 24, 6: 6, 7: 12})
    check(nx.node_connectivity(d) == 5 and short_separators(g, d) == {(5, (5, 75)): 24})
    singles = list(paths(g, m))
    check(len(singles) == 96)
    count = 0
    for p in singles:
        conflict(g, m, p)
    for p, q in combinations(singles, 2):
        if set(p).isdisjoint(q):
            conflict(g, m, p, q)
            count += 1
    check(count == 4038)
    exchange(g, m, [0, 32, 37, 2], [1, 36, 45, 12], [7, 38, 46, 13])
    paired(g, m)
    print("80 vertices, 96 single and 4038 pair conflicts, triple and paired cut of nine succeed")


def reachable():
    # A second plantri dual (-ad -c3 12). It has small cyclic cuts.
    g = nx.Graph([(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 3), (2, 6), (3, 7),
                  (4, 8), (4, 9), (5, 9), (5, 10), (6, 7), (6, 10), (7, 11), (8, 12),
                  (8, 13), (9, 14), (10, 11), (11, 12), (12, 15), (13, 15), (13, 16),
                  (14, 17), (14, 18), (15, 19), (16, 17), (16, 19), (17, 18), (18, 19)])
    geometry(g)
    m = {(0, 2), (5, 10), (14, 17)}
    state(g, m)
    check(all(not nx.is_bipartite(remainder(g, delete)) for delete in combinations(g.edges(), 2)))
    for p in ([4, 8], [7, 11], [13, 16], [15, 19], [6, 10, 5, 9], [1, 4, 8, 12]):
        m = exchange(g, m, p)
    check(set(g)-{x for e in m for x in e} == {3, 18})
    check(len([conflict(g, m, p) for p in paths(g, m)]) == 13)
    # Even without a rank gain this square unlocks the final path.
    m ^= edges([1, 4, 9, 5, 1])
    check(len(m) == 9)
    t = exchange(g, m, [3, 7, 11, 12, 8, 13, 16, 17, 14, 18])
    check(nx.is_perfect_matching(g, t))
    print("20 cubic vertices, maximum cut, six improvements, 13 conflicts, square then path")


def strip(k, outer):
    """Replace each of the indicated pairs of wires with a square in cyclic order."""
    g = nx.Graph()
    ends = [0, 1, 2]
    g.add_edges_from(combinations(ends, 2))
    t = 3+12*k
    m = {(1, 2), (t, t+1)} if outer else {(0, 2), (t, t+2)}
    for i, (p, q) in enumerate([(0, 1), (0, 2), (1, 2)]*k):
        a, b, c, d = range(3+4*i, 7+4*i)
        g.add_edges_from([(ends[p], a), (ends[q], b), (a, b), (a, c), (b, d), (c, d)])
        m.update([(a, c), (b, d)])
        ends[p], ends[q] = c, d
    g.add_edges_from(combinations(range(t, t+3), 2))
    g.add_edges_from((ends[i], t+i) for i in range(3))
    return g, m


def solution(k, selected):
    """One common wire is selected at every cross section."""
    a, b = sorted({0, 1, 2}-{selected})
    t = 3+12*k
    m = {(a, b), (t+a, t+b)}
    prev = selected
    for i, pair in enumerate([(0, 1), (0, 2), (1, 2)]*k):
        x = 3+i*4
        if selected in pair:
            j = pair.index(selected)
            m.update([(prev, x+j), (x+1-j, x+3-j)])
            prev = x+j+2
        else:
            m.update([(x, x+1), (x+2, x+3)])
    m.add((prev, t+selected))
    return m


def enter(g, m, k, w):
    """At even length, reach the outer state by a sequence of single legal moves."""
    t = 3+12*k
    cycles = [[0, 1, 2], [t, t+1, t+2]]
    initial = {(1, 2), (t, t+1)}
    routes = []
    for i in range(8, len(w), 8):
        cycles.append(w[i-6:i+1])
        initial.add(edge(w[i-1], w[i]))
        p = [w[i-6], w[i], w[i-1], w[i+5]]
        check(edge(p[0], p[1]) in m and edge(p[2], p[3]) in m)
        routes.append(p)
    # Disjoint odd cycles give a lower bound for the uncut edges of any cut.
    used = set()
    for c in cycles:
        cycle = edges(c+c[:1])
        check(len(cycle) == len(c) and len(c) % 2 == 1 and not (used & cycle))
        check(all(g.has_edge(*e) for e in cycle))
        used |= cycle
    check(len(cycles) == len(initial) == 3*k//2+1)
    state(g, initial)
    fixed = {e for e in m-initial if not any(set(e).intersection(p) for p in routes)}
    current = initial
    for e in sorted(fixed):
        current = exchange(g, current, e)
    for p in routes:
        current = exchange(g, current, p)
    check(current == m)


def verify_strip(k, outer):
    g, m = strip(k, outer)
    q = state(g, m)
    geometry(g)
    h = remainder(g, m)
    a, b = sorted(v for v in g if h.degree[v] == 3)
    w = nx.shortest_path(h, a, b)
    check(len(w) == 12*k and len(list(nx.bridges(h))) == len(w)-1)
    if outer:
        check(k % 2 == 0)
        enter(g, m, k, w)
    # Check every word permitted by the cap law, including a complete
    # Tait colouring for each by alternation on the residual cycles.
    for j in range(3):
        t = solution(k, j)
        r = state(g, t)
        check(nx.is_perfect_matching(g, t))
        delta = nx.Graph(list(t ^ m))
        parts = [delta.subgraph(c) for c in nx.connected_components(delta)]
        check(len(parts) == k+1)
        check(sum(len(c) == c.size() == 4 for c in parts) == k)
        check(sum(r[x] != r[y] for x, y in t-m) == 2*k+1)
        flips = sum(r[x] == r[y] for x, y in pairwise(w))
        check(flips == (2*k + (2 if j == 1 else -1) if outer else 2*k))
        colours = {e: 2 for e in t}
        for c in nx.cycle_basis(remainder(g, t)):
            check(len(c) % 2 == 0)
            for i, e in enumerate(pairwise(c+c[:1])):
                colours[edge(*e)] = i % 2
        check(all({colours[edge(v, u)] for u in g[v]} == {0, 1, 2} for v in g))


if __name__ == "__main__":
    twenty()
    icosahedron()
    eighty()
    outside_cut()
    reachable()
    for length in (1, 2, 4, 10):
        verify_strip(length, False)
        if length % 2 == 0:
            verify_strip(length, True)
    print("Three-wire strip, both cap placements, all three choices, through 10 blocks")
