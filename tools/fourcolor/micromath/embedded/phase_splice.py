"""An opening where two odd circuits succeed and no even pair can separate.

Run with Python and NetworkX. The numbered vertices are the triangles
of the input sphere in lexicographic order. All cover and matching
checks in this file are finite program checks.
"""

from collections import Counter

import networkx as nx

from augment import check, edge, geometry, perfect, remainder, short_separators
from four_port import dual
from phase_barriers import single
from phase_hex_exchange import fresh
from phase_nine_choice import ready


ROWS = ((1, 2, 3, 4, 7), (2, 3, 5, 6), (4, 5, 8), (6, 7, 9, 10),
        (7, 8, 11, 12), (6, 8, 13, 14), (9, 14), (10, 11), (12, 13),
        (10, 14, 15), (11, 15), (12, 15, 16), (13, 16), (14, 16),
        (15, 16), (16,), ())
HEX = (4, 2, 8, 14, 15, 13)


def lengths(z):
    return tuple(sorted(map(len, nx.connected_components(z))))


def factors(g, x, y):
    """Degree-two vertices must use both edges. Each other vertex omits one."""
    u = g.copy()
    u.remove_nodes_from([x, y])
    check(set(dict(u.degree()).values()) == {2, 3})
    for omitted in perfect(u, {i for i in u if len(u[i]) == 3}):
        z = remainder(u, omitted)
        check(all(len(z[i]) == 2 for i in z))
        yield z


def replace(z, h):
    x, a, b, c, d, y = h
    check(not z.has_edge(b, c))
    new = z.copy()
    new.remove_edge(a, b)
    new.remove_edge(c, d)
    new.add_edges_from([(a, x), (x, y), (y, d), (b, c)])
    return new


def complement(g, new):
    check(set(new) == set(g) and all(len(new[i]) == 2 for i in g))
    m = {edge(i, j) for i, j in g.edges() if not new.has_edge(i, j)}
    check(nx.is_perfect_matching(g, m) and remainder(g, m).edges() == new.edges())
    return m


def paint(g, z, h, new):
    """Choose one flip per path. Verify all three actual edges at every vertex."""
    x, a, b, c, d, y = h
    free = remainder(z, [(a, b), (c, d)])
    m = complement(g, new)
    ok = ready(g, m)
    labels, stubs, pieces = {}, {}, []
    for part in nx.connected_components(free):
        ends = sorted(part.intersection({a, b, c, d}))
        if not ends:
            if len(part) % 2:
                check(not ok)
                return
            cycle = nx.find_cycle(free, source=min(part))
            pieces.append({edge(u, v): k % 2 for k, (u, v) in enumerate(cycle)})
        else:
            i, j = ends
            path = nx.shortest_path(free, i, j)
            check(set(path) == part)
            labels[i] = labels[j] = len(pieces)
            stubs[i], stubs[j] = 0, len(path) % 2
            pieces.append({edge(u, v): k % 2
                           for k, (u, v) in enumerate(zip(path, path[1:]), 1)})
    check(sum(stubs.values()) % 2 == 0)
    check(ok == (labels[b] != labels[c] or stubs[b] == stubs[c]))
    if not ok:
        return
    flip = labels[a] if stubs[a] != stubs[d] else None
    ink = {e: 2 for e in m}
    for i, piece in enumerate(pieces):
        ink.update({e: t ^ (i == flip) for e, t in piece.items()})
    t = {i: k ^ (labels[i] == flip) for i, k in stubs.items()}
    check(t[a] == t[d] and t[b] == t[c])
    ink.update({edge(a, x): t[a], edge(x, y): 1-t[a], edge(y, d): t[d], edge(b, c): t[b]})
    check(set(ink) == {edge(u, v) for u, v in g.edges()})
    check(all({ink[edge(u, v)] for v in g[u]} == {0, 1, 2} for u in g))


def splice(g, z, h):
    x, a, _, _, d, _ = h
    check(not nx.has_path(z, a, d))
    new = replace(z, h)
    paint(g, z, h, new)
    merged = set(h)
    for part in nx.connected_components(z):
        if not part.isdisjoint(h):
            merged.update(part)
        else:
            check(nx.node_connected_component(new, min(part)) == part)
    check(nx.node_connected_component(new, x) == merged)
    m = complement(g, new)
    untouched_even = all(len(c) % 2 == 0 for c in nx.connected_components(z)
                         if c.isdisjoint(h))
    check(ready(g, m) == untouched_even)
    return lengths(new), untouched_even


def check_mark(g):
    x, a, _, _, d, y = HEX
    pairs = list(fresh(g, (x, y)))
    check(len(pairs) == 6 and all(not ready(g, m) for pair in pairs for m in pair))
    even = {frozenset(f ^ h) for f, h in pairs}
    seen, changes = set(), {}
    total = Counter()
    for z in factors(g, x, y):
        sizes = lengths(z)
        total[sizes] += 1
        if all(n % 2 == 0 for n in sizes):
            seen.add(frozenset(edge(i, j) for i, j in z.edges()))
        if not nx.has_path(z, a, d):
            changes[sizes] = splice(g, z, HEX)
    check(seen == even and len(even) == 6)
    check(total == {(28,): 6, (5, 23): 1, (9, 19): 1, (5, 11, 12): 1,
                    (5, 8, 15): 1, (5, 5, 18): 1})
    check(changes == {(5, 23): ((30,), True), (5, 8, 15): ((15, 15), False),
                      (5, 5, 18): ((5, 25), False)})
    print("Marked covers", dict(sorted(total.items())))
    print("Separated covers and splices", dict(sorted(changes.items())))


def replay():
    g = dual(ROWS)
    d = geometry(g)
    check(len(g) == 30 and Counter(dict(d.degree()).values()) == {5: 12, 6: 5})
    check(short_separators(g, d) == {(5, (5, 25)): 12})
    check(min(nx.shortest_path_length(remainder(g, [(i, j)]), i, j)
              for i, j in g.edges()) == 4)
    emb = nx.check_planarity(g)[1]
    result = Counter()
    marked = False
    for i, j, data in d.edges(data=True):
        single(g, d, i, j)
        mark = data["primal"]
        check(next(fresh(g, mark), None) is not None)
        if {len(d[i]), len(d[j])} != {5, 6}:
            continue
        p, h = sorted((emb.traverse_face(*uv) for uv in (mark, mark[::-1])), key=len)
        h = h[1:] + h[:1]
        x, a, b, c, t, y = h
        if mark == (4, 13):
            check((x, a, b, c, t, y) in (HEX, HEX[::-1]))
            check(set(p) == {4, 3, 11, 20, 13})
            marked = True
        good = set()
        for z in factors(g, x, y):
            if not nx.has_path(z, a, t) and splice(g, z, h)[1]:
                good.add(all(n % 2 == 0 for n in lengths(z)))
        result["even" if True in good else "odd only" if good else "none"] += 1
    check(marked)
    check_mark(g)
    print("Pentagon-hexagon contacts", dict(result))
    check(result == {"even": 14, "odd only": 12})


# A second sphere where the splice leaves two even circuits untouched.
SECOND = ((1, 2, 3, 8, 31), (2, 3, 4, 6, 13, 27), (11, 13, 30, 31), (4, 7, 8, 32),
          (6, 17, 32), (11, 12, 13, 16, 19, 27), (15, 17, 27), (8, 9, 10, 29, 32),
          (29, 31), (10, 20, 21, 22, 29), (17, 21, 32), (13, 19, 30), (14, 16, 19, 23),
          (27,), (16, 23, 24, 26), (17, 21, 22, 27), (26, 27), (21, 32),
          (19, 23, 25, 30, 31), (23, 30), (22, 27, 28, 29), (22,), (27,), (24, 25),
          (25, 26, 28, 29), (29, 31), (27, 28), (28,), (29,), (31,), (31,), (), ())


def untouched():
    g = dual(SECOND)
    d = geometry(g)
    check(len(g) == 62 and short_separators(g, d) == {(5, (5, 57)): 20})
    h = (24, 44, 35, 36, 17, 16)
    emb = nx.check_planarity(g)[1]
    check(set(h) in (set(emb.traverse_face(i, j)) for i, j in [(16, 24), (24, 16)]))
    omitted = {(0, 1), (2, 4), (3, 14), (5, 10), (6, 13), (8, 9), (11, 12),
               (15, 29), (18, 19), (20, 21), (22, 23), (26, 28), (27, 31), (30, 60),
               (32, 34), (33, 55), (35, 36), (37, 49), (38, 41), (39, 40), (42, 43),
               (45, 46), (47, 61), (48, 50), (51, 52), (53, 54), (56, 57), (58, 59)}
    z = remainder(g, omitted)
    z.remove_nodes_from([24, 16])
    check(lengths(z) == (5, 16, 18, 21) and all(len(z[i]) == 2 for i in z))
    result = splice(g, z, h)
    check(result == ((16, 18, 28), True))
    print("Second splice", lengths(z), result[0])


def alternate():
    """Moving a single diagonal defeats split supply at a prescribed hexagon."""
    rows = list(ROWS)
    # The old triangulation diagonal 5--14 changes to 6--13.
    rows[5] = (6, 8, 13)
    rows[6] = (9, 13, 14)
    g = dual(tuple(rows))
    dd = geometry(g)
    check(Counter(dict(dd.degree()).values()) == {5: 12, 6: 5})
    check(short_separators(g, dd) == {(5, (5, 25)): 12})
    check(min(nx.shortest_path_length(remainder(g, [(i, j)]), i, j)
              for i, j in g.edges()) == 4)
    for i, j, data in dd.edges(data=True):
        single(g, dd, i, j)
        check(next(fresh(g, data["primal"]), None) is not None)
    h = (7, 16, 19, 18, 10, 6)
    x, a, b, c, t, y = h
    emb = nx.check_planarity(g)[1]
    faces = [emb.traverse_face(i, j) for i, j in [(x, y), (y, x)]]
    check(sorted(map(len, faces)) == [5, 6] and set(max(faces, key=len)) == set(h))
    result = Counter()
    for z in factors(g, x, y):
        if z.has_edge(b, c):
            result["middle edge retained"] += 1
        elif not nx.has_path(z, a, t):
            sizes, ok = splice(g, z, h)
            check(not ok)
            result["split", lengths(z), sizes] += 1
        else:
            check(lengths(z) == (28,))
            new = replace(z, h)
            paint(g, z, h, new)
            result["one loop", lengths(new)] += 1
            check(ready(g, complement(g, new)) == (lengths(new) == (8, 22)))
    check(result == {"middle edge retained": 4,
                     ("split", (5, 9, 14), (9, 21)): 1,
                     ("split", (8, 9, 11), (11, 19)): 1,
                     ("one loop", (8, 22)): 2, ("one loop", (15, 15)): 1})
    print("Alternative contact", dict(result))


if __name__ == "__main__":
    replay()
    untouched()
    alternate()
