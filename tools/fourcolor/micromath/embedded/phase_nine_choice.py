"""What a tight nine-cycle can and cannot tell the next exchange.

Each upper triangle defines a triangulation. The two masks use
lexicographic cubic edge order. Each original mark has a specified
endpoint x. Order the nine-cycle from x in the displayed direction.
"""

import networkx as nx

from augment import check, edge, geometry, remainder, short_separators
from four_port import dual, inputs
from phase_barriers import options, single


ROWS = (
    (
        (1, 2, 3, 4, 12), (2, 4, 5, 6, 21), (10, 12, 21), (4, 12, 13, 14, 15), (5, 14),
        (6, 14, 16), (7, 16, 21), (8, 16, 21, 26), (9, 10, 11, 17, 18, 21, 26),
        (11, 18, 19, 20, 22), (11, 12, 21), (12, 22), (13, 22), (15, 22, 23, 24),
        (15, 16, 26), (17, 24, 26), (26,), (18, 24, 25, 26), (19, 25), (20, 25, 27),
        (22, 23, 27), (), (23,), (24, 27), (25, 27), (27,), (), (),),
    (
        (3, 10, 12, 21, 23, 27), (2, 4, 5, 6, 7, 8, 16), (4, 6, 12, 21), (4, 5, 21, 27),
        (5, 21), (16, 27), (8, 10, 12, 17), (8, 14, 16, 26), (17, 26), (11, 15, 18, 22, 24),
        (11, 12, 17, 18, 23, 25), (18, 22, 23), (21,), (14, 19, 20, 22, 24, 26), (16, 20, 26),
        (18, 19, 24, 25), (20, 27), (19, 25, 26), (25,), (24, 25, 26), (22, 27), (),
        (23, 24, 27), (27,), (), (), (), (),),
    (
        (1, 3, 4, 12, 22), (2, 4, 6, 12, 21), (8, 10, 11, 12, 21), (4, 5, 13, 22), (5, 6),
        (6, 7, 13, 14, 15, 16), (7, 21), (8, 16, 21, 26), (10, 18, 21, 26),
        (10, 11, 18, 19, 20), (11, 18), (12, 20, 23), (22, 23), (15, 22, 23, 24),
        (15, 16, 17, 25), (24, 25), (17, 26), (18, 19, 25, 26), (19, 26), (20, 25, 27),
        (23, 27), (), (23,), (24, 27), (25, 27), (27,), (), (),)
)
START = (
    (95227371770760787399873, 43765203341251960916754, 40, 17, 15),
    (233798822037761828102465, 57704913653816221320844, 26, 23, 17),
    (11073092178850005672082, 116344246241074022226465, 31, 44, 15),
)


def ready(g, m):
    """Supply the disjoint matching on success."""
    c = remainder(g, m)
    if not nx.is_bipartite(c):
        return False
    other = set()
    for part in nx.connected_components(c):
        cycle = nx.find_cycle(c, source=min(part))
        check(len(cycle) == len(part) and len(cycle) % 2 == 0)
        other.update(edge(i, j) for i, j in cycle[::2])
    check(nx.is_perfect_matching(g, other) and not other & m)
    return True


def finishes(g, m):
    return [(e, t) for e, choices in options(g, m) for t in choices if ready(g, t)]


def boundary(g, rim, legs, m):
    """Local matching plus all open exterior paths and their parities."""
    slots = set(rim)
    local = tuple(0 if edge(i, rim[(k+1) % 9]) in m else
                  1 if edge(i, rim[k-1]) in m else 2 for k, i in enumerate(rim))
    outside = remainder(g, m).subgraph(set(g) - slots)
    paths = []
    odd_closed = 0
    for part in nx.connected_components(outside):
        ports = tuple(k for k, j in enumerate(legs) if j in part and edge(rim[k], j) not in m)
        if ports:
            check(len(ports) == 2 and outside.subgraph(part).size() == len(part)-1)
            paths.append((ports, len(part) % 2))
        else:
            check(outside.subgraph(part).size() == len(part))
            odd_closed += len(part) % 2
    return local, sorted(paths), odd_closed


def rim_view(g, faces, rim, legs, f, h, near, far):
    """Retain the cyclic order up to reflection and the induced one-step neighbourhood."""
    ok, emb = nx.check_planarity(g)
    check(ok)

    def turn(i):
        u = rim[i]
        row = list(emb.neighbors_cw_order(u))
        return (row.index(rim[(i+1) % 9]) - row.index(rim[i-1])) % 3

    turns = [turn(i) == turn(0) for i in range(9)]
    ids = {v: i for i, v in enumerate(rim)}
    for k, v in enumerate(legs):
        if v not in ids:
            ids[v] = 9+k
    check(len(ids) == 16)
    induced = sorted((edge(ids[i], ids[j]), edge(i, j) in f, edge(i, j) in h)
                     for i, j in g.edges() if i in ids and j in ids)
    labels = sorted((ids[v], v in near, v in far) for v in ids)
    sizes = [(faces[edge(v, rim[(i+1) % 9])], faces[edge(v, legs[i])])
             for i, v in enumerate(rim)]
    return turns, induced, labels, sizes


def replay(n):
    a, b, x, first, cuts = START[n]
    g = dual(ROWS[n])
    d = geometry(g)
    check(len(g) == 52 and g.size() == 78 and len(d) == 28)
    check(short_separators(g, d) == {(5, (5, 47)): cuts})
    check(min(nx.shortest_path_length(remainder(g, [(i, j)]), i, j)
              for i, j in g.edges()) == 4)
    for i, j in d.edges():
        single(g, d, i, j)
    faces = {z["primal"]: sorted([len(d[i]), len(d[j])]) for i, j, z in d.edges(data=True)}
    f, h = map(frozenset, inputs(g, [a, b]))
    mark, = f & h
    y, = set(mark) - {x}
    check(faces[mark] == [5, 6])
    for q in (f, h):
        check(nx.is_perfect_matching(g, q) and not ready(g, q) and not finishes(g, q))

    near = nx.node_connected_component(remainder(g, h), x)
    far = nx.node_connected_component(remainder(g, h), y)
    check(not near & far and near | far == set(g))
    rim = [i for i, j in nx.find_cycle(remainder(g, f), source=x)]
    check(len(rim) == 9 and rim[0] == x)
    if rim[1] != first:
        rim = rim[:1] + rim[1:][::-1]
    check(rim[1] == first)
    legs = [next(j for j in g[i] if edge(i, j) in f) for i in rim]
    check(legs[0] == y)
    chord, = [e for e in f if set(e) <= set(rim)]
    check(set(chord) <= near)
    check([k for k, v in enumerate(rim) if v in far] == [4, 5])
    view = [rim_view(g, faces, rim, legs, f, h, near, far),
            boundary(g, rim, legs, f), boundary(g, rim, legs, h)]
    local = {e: qs for e, qs in options(g, h) if set(e) <= set(rim)}
    pivots = [edge(rim[i], rim[i+1]) for i in (3, 5)]
    check(set(local) == set(pivots))
    counts = []
    for e in pivots:
        m, = local[e]
        check(h & m == {e} and m != f and not ready(g, m))
        view.append(boundary(g, rim, legs, m))
        counts.append(len(finishes(g, m)))
        # Every stall here admits a step elsewhere followed by a finish.
        if not counts[-1]:
            check(any(finishes(g, q) for z, qs in options(g, m) if z != e for q in qs))
    check(counts == ([0, 5], [1, 0], [0, 0])[n])
    if n == 2:
        for q, expected in ((f, 6), (h, 10)):
            ok = [e for e, moves in options(g, q) if any(finishes(g, w) for w in moves)]
            check(len(ok) == expected and not set(ok) & set(pivots))
    print("mark", mark, "chord", chord, "pivots", pivots, "finishing changes", counts)
    return view


if __name__ == "__main__":
    left, right, _ = [replay(n) for n in range(3)]
    check(left == right)
    print("same rim data and parity-labelled returns before and after each pivot")
