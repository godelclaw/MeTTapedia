"""An annular obstruction to optimal independent colour classes, with a uniform lift."""

from collections import Counter
from itertools import combinations

import networkx as nx

from augment import check
from phase_island import cubic, triangles
from phase_jump_cover import recognize


def chain(n, blocks):
    check(n >= 5 and blocks > 0)
    t = nx.Graph()
    marks = set()
    paint = {}

    def v(z, side, row, i):
        return 12*n*z + n*(row+6*side) + (i % n)

    # Colours of the small capped antiprism, then the repeated disk lift.
    top = [i % 2 for i in range(n)]
    bottom = [a+2 for a in top]
    if n % 2:
        top[-3:], bottom[-3:] = [0, 3, 1], [1, 2, 3]
    if n % 3 == 0:
        top = [(2*i) % 3+1 for i in range(n)]
        bottom = [(2*i+1) % 3+1 for i in range(n)]
    for z in range(blocks):
        for i in range(n):
            t.add_edge(v(z, 0, 0, i), v(z, 1, 0, i))
            t.add_edge(v(z, 0, 0, i+1), v(z, 1, 0, i))
            if z:
                t.add_edge(v(z, 0, 5, i), v(z-1, 1, 5, i))
                t.add_edge(v(z, 0, 5, i+1), v(z-1, 1, 5, i))
        for b, (h, rim) in enumerate(((2 if n % 3 else 0, top), (0, bottom))):
            pole = 12*n*blocks+b
            end = z == (blocks-1 if b else 0)
            for i in range(n):
                u, x, y, q, r, c = [v(z, b, j, i) for j in range(6)]
                un, _, yn, _, rn, cn = [v(z, b, j, i+1) for j in range(6)]
                t.add_edges_from([(u, un), (u, x), (un, x), (u, y),
                                  (x, y), (x, yn), (x, q), (y, q), (yn, q), (y, r),
                                  (q, r), (q, rn), (q, c), (r, c), (rn, c), (c, cn)])
                marks.update((x, r))
                if end:
                    t.add_edge(pole, c)
                    paint[pole] = h
                    marks.add(pole)
                a, d = rim[(i+1) % n], rim[(i+2) % n]
                paint.update({u: rim[i], x: h, y: a, q: h ^ a ^ d, r: h, c: a})
    return t, marks, paint


def small_rings(t):
    # A triangulation of minimum degree five. Check facial triangles,
    # no chordless quadrilateral, and that every chordless pentagon
    # bounds the star of a single vertex of degree five.
    ok, p = nx.check_planarity(t)
    check(ok and t.size() == 3*len(t)-6 and min(dict(t.degree()).values()) >= 5)
    p.check_structure()
    faces = {tuple(sorted(p.traverse_face(i, j))) for i, j in p.edges()}
    check(faces == triangles(t) and len(faces) == 2*len(t)-4)
    links = {frozenset(t[i]) for i in t if t.degree(i) == 5}
    loops = set()
    for x in t:
        for i, j in combinations(t[x], 2):
            if j in t[i]:
                continue
            check(set(t[i]).intersection(t[j]) <= set(t[x]) | {x})
            for a in set(t[i]) - set(t[x]) - {x}:
                for b in set(t[j]).intersection(t[a]) - set(t[x]) - set(t[i]):
                    loops.add(frozenset((i, j, x, a, b)))
    check(loops == links)


def trial(n, blocks, full=False):
    t, a, w = chain(n, blocks)
    small_rings(t)
    if full:
        recognize(cubic(t))  # includes the direct primal cut test
    check(len(t) == 12*n*blocks+2 and set(t) == set(w))
    check(t.subgraph(a).size() == 0 and len(a) == 4*n*blocks+2)
    check(sum(t.degree(i) for i in a) == 20*n*blocks+2*n)
    check(all(w[i] != w[j] for i, j in t.edges()))
    sizes = Counter(w.values())
    if n % 3:
        check(max(sizes.values())+blocks <= len(a))
        for z in range(blocks):
            belt = {12*n*z + 6*n*b+i for b in range(2) for i in range(n)}
            check({w[i] for i in belt} == set(range(4)) and not a & belt)
    else:
        check({i for i in t if w[i] == 0} == a)
    print(n, blocks, len(t), len(a), sorted(sizes.values()), len(a)-max(sizes.values()))


if __name__ == "__main__":
    trial(6, 1)  # control, the period obstruction disappears
    trial(7, 1, full=True)
    trial(8, 3)
    trial(7, 9)
