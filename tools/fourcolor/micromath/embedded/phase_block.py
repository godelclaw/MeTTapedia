"""An octagon with three paths through a strip of any positive length.

The two poles and the two rings define the triangular sphere. Its dual
is built from actual triangles, then compared with the layout used in
the Lean distance theorem. Run with Python and NetworkX.
"""

from collections import Counter
from itertools import pairwise
from pathlib import Path
import re

import networkx as nx

from augment import check, edge, geometry, perfect, short_separators
from four_port import dual
from phase_nine_choice import ready
from phase_opposite import inspect, ring


def sphere(r):
    """Ring vertices u_i and v_i, with triangles P_i, A_i, B_i, Q_i."""
    def u(i):
        return i % r

    def v(i):
        return r + i % r

    def tri(*vs):
        return tuple(sorted(vs))

    p = [tri(2*r, u(i), u(i+1)) for i in range(r)]
    a = [tri(u(i), u(i+1), v(i)) for i in range(r)]
    b = [tri(v(i-1), v(i), u(i)) for i in range(r)]
    q = [tri(2*r+1, v(i-1), v(i)) for i in range(r)]
    faces = p+a+b+q
    index = {f: i for i, f in enumerate(sorted(faces))}
    sides = Counter(e for f in faces for e in ring(f))
    check(len(index) == 4*r and len(sides) == 6*r and set(sides.values()) == {2})
    g = dual(tuple(tuple(j for k, j in sides if i == k) for i in range(2*r+2)))
    check(set(g) == set(index.values()))
    w = tuple(index[f] for f in (a[0], p[0], p[-1], a[-1], b[0], q[0], q[1], b[1]))
    rows = [[index[f] for f in (p[i], a[i], b[i+1], q[i+1])] for i in range(1, r-1)]
    wanted = set(ring(w)) | {edge(w[0], w[4])}
    for line in rows:
        wanted.update(edge(i, j) for i, j in pairwise(line))
    for l, t in pairwise(rows):
        wanted.update(edge(l[i], t[j]) for i, j in ((0, 0), (2, 1), (3, 3)))
    for i, j in zip((1, 7, 6, 2, 3, 5), rows[0][:2]+[rows[0][3], rows[-1][0]]+rows[-1][2:]):
        wanted.add(edge(w[i], j))
    check(wanted == {edge(i, j) for i, j in g.edges()})
    d = geometry(g)
    check(Counter(dict(d.degree()).values()) == {5: 2*r, r: 2})
    check(short_separators(g, d) == {(5, (5, 4*r-5)): 2*r})
    emb = nx.check_planarity(g)[1]
    check({frozenset(emb.traverse_face(i, j)) for i, j in (w[::4], w[::4][::-1])} ==
          {frozenset(w[:5]), frozenset(w[4:]+w[:1])})
    return g, w, [x for row in rows for x in row]


def pattern(name):
    directory = Path(__file__).resolve().parents[4] / "lean/fourcolor-classical/MettapediaFourColor"
    source = "Mate" if name == "start" else "Correction"
    text = (directory / f"LocalPortBridge{source}.lean").read_text()
    raw = re.search(rf"def {name} : Pattern where\s+partner := !\[([\d,\s]+)\]", text)
    p = list(map(int, raw[1].split(",")))
    check(len(p) == 36 and all(i != j and p[j] == i for i, j in enumerate(p)))
    return {edge(i, j) for i, j in enumerate(p)}


def blocks(n):
    g, w, vertices = sphere(9*n+2)
    a, b, c = map(pattern, ("start", "fixed", "spare"))
    move = [8, 9, 10, 13, 14, 17, 16, 12]
    check(a ^ b == set(ring(move)) and b.isdisjoint(c))
    exterior = g.subgraph(vertices)

    def at(m, k):
        return {edge(vertices[36*k+i], vertices[36*k+j]) for i, j in m}

    def assign(m):
        return set().union(*(at(m, k) for k in range(n)))

    m = assign(a)
    for k in range(n):
        check(nx.is_perfect_matching(exterior, m))
        marks = [vertices[36*k+j] for j in (16, 17, 18, 21, 20)]
        check(all(g.has_edge(*e) and e not in m for e in ring(marks)))
        check(inspect(g, w, m)[2] == 0)
        m ^= at(set(ring(move)), k)
    check(m == assign(b) and inspect(g, w, m) == ([], False, 2))
    for side in (0, 1):
        f = m | set(ring(w)[side::2])
        h = assign(c) | set(ring(w)[1-side::2])
        check(nx.is_perfect_matching(g, f) and nx.is_perfect_matching(g, h))
        ink = {edge(i, j): 2-(edge(i, j) in f)-2*(edge(i, j) in h) for i, j in g.edges()}
        check(all({ink[edge(i, j)] for j in g[i]} == {0, 1, 2} for i in g))
    print(n, "blocks,", len(g), "vertices, both fillings reconstructed")


def short_example():
    """A smaller two-step example with an exhaustive one-step comparison."""
    g, w, vertices = sphere(13)
    start = {(5,6), (8,10), (9,12), (11,13), (14,19), (15,18), (16,43), (17,22),
             (20,21), (23,24), (25,46), (26,28), (27,30), (29,31), (32,37), (33,36),
             (34,49), (35,38), (41,42), (44,45), (47,48), (50,51)}
    check(nx.is_perfect_matching(g.subgraph(vertices), start))
    counts = Counter()
    best = None
    for m in perfect(g, set(vertices)):
        paths = nx.Graph(list(m ^ start))
        k = nx.number_connected_components(paths)
        ok = any(ready(g, m | set(ring(w)[i::2])) for i in (0, 1))
        counts[k, ok] += 1
        if ok and (best is None or k < best[0]):
            best = k, paths
    check(counts[0, False] == 1 and counts[1, False] == 34 and sum(counts.values()) == 657)
    check(sum(v for (k, ok), v in counts.items() if ok) == 314 and best[0] == 2)
    m = start.copy()
    for part in nx.connected_components(best[1]):
        m ^= {edge(i, j) for i, j in best[1].subgraph(part).edges()}
        check(nx.is_perfect_matching(g.subgraph(vertices), m))
    check(inspect(g, w, m)[2] > 0)
    print("52 vertices, 34 single changes fail, 314 of 657 matchings succeed")


if __name__ == "__main__":
    short_example()
    for count in (1, 2, 5):
        blocks(count)
