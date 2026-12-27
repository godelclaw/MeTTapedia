"""Fixed membership, displacements and a change of side at a pentagon."""

from collections import Counter
from itertools import combinations
from pathlib import Path
import re

import networkx as nx

from four_port import check, count_named, edge, travel
from phase_halo import small_rings
from phase_island import cubic
from phase_jump_cover import recognize
from phase_odd_moves import Dual, Opening, SITES, dual, field, inputs, verify
from phase_residue import solve, tighten


def read(g, m, start):
    op = Opening(g, m)
    check(not op.verify(start) and len(set(op.word(start))) == 1)
    d = Dual(op)
    p = tuple(d.lift(start))
    arcs = dict(zip(op.edges, d.arcs, strict=True))
    arcs[m] = d.u, d.v
    verify(g, field(arcs, p), {m})
    t = nx.Graph()
    t.add_edges_from(arcs.values())
    check(p[d.u] == p[d.v] == 0 and len(t) == len(p))
    return t, (d.u, d.v), p, arcs


def attempt(t, marks, g, arcs):
    check(t.subgraph(marks).size() == 0)
    rest = t.subgraph(set(t)-marks)
    rows, _, forms = tighten(rest)
    if forms is None:
        return "zero"
    try:
        w, last, _ = solve(rows, forms, limit=8)
    except ValueError as exc:
        if str(exc) != "no one- or two-group move":
            raise
        return "wide"
    q = dict(zip(sorted(rest), w, strict=True))
    q.update(dict.fromkeys(marks, 3))
    check({i for i in t if q[i] == 3} == marks)
    check(all(q[x] != q[y] for x, y in t.edges()))
    verify(g, field(arcs, q), set())
    return last


def test(g, m, start, centre=None):
    t, ends, p, arcs = read(g, m, start)
    if centre is None:
        centre = next(v for v in ends if t.degree(v) == 5)
    check(centre in ends and t.degree(centre) == 5)
    same, shifted = [], []
    for k in (1, 2, 3):
        marks = {i for i in t if p[i] == k}
        same.append(attempt(t, marks, g, arcs))
        if len(set(t[centre]) & marks) == 1:
            shifted.append(attempt(t, (marks-set(t[centre])) | {centre}, g, arcs))
    check(len(shifted) == 2)
    return same, shifted


def ring():
    for rows, m, masks, _ in SITES:
        g = dual(rows)
        start = Opening(g, m).start(*inputs(g, masks))
        same, shifted = test(g, m, start)
        check(any(isinstance(i, int) for i in same))
        print("initial", m, same, shifted)
    rows, m, masks, _ = SITES[1]
    g = dual(rows)
    start = Opening(g, m).start(*inputs(g, masks))
    path, loop = travel(g, (35, 37, 50, 34, 33), start)
    check(loop and len(path) == 40)
    first, second, lost, wide = Counter(), Counter(), [], []
    for i, (m, t) in enumerate(path):
        same, shifted = test(g, m, t, 20)
        first.update(same)
        second.update(shifted)
        if same == ["zero"]*3:
            lost.append(i)
            check(2 in shifted)
        if not any(isinstance(j, int) for j in shifted):
            wide.append(i)
    print("unchanged", dict(first), "slides", dict(second))
    print("all unchanged forced zero", lost, "slides unresolved", wide)
    check(len(lost) == 8)


def window():
    # Build exactly the enumerated graph and colourings used in Lean.
    root = Path(__file__).resolve().parents[4]
    lean = (root / "lean/fourcolor-classical/MettapediaFourColor/"
            "LocalPortResidueWindow.lean").read_text()
    raw = lean.split("def net : Edges :=", 1)[1].split("def code", 1)[0]
    edges = [tuple(map(int, e)) for e in re.findall(r"\((\d+),(\d+)\)", raw)]
    check(len(set(edges)) == len(edges) == 78)

    def names(name):
        block = lean.split("def "+name+" (i", 1)[1]
        return tuple(map(int, block.split("[", 1)[1].split("]", 1)[0].split(",")))

    p, q = names("atGap"), names("afterMove")
    check(len(p) == len(q) == 28 and set(p) == set(q) == set(range(4)))
    t = nx.Graph(edges)
    rows, m, masks, _ = SITES[2]
    base = dual(rows)
    old, *_ = read(base, m, Opening(base, m).start(*inputs(base, masks)))
    old.remove_edge(10, 11)
    old.add_edge(5, 20)
    check(set(t) == set(old) and set(edges) == {edge(i, j) for i, j in old.edges()})
    small_rings(t)
    check(set(t[19]) == {11, 18, 20, 25, 27})
    check(set(t[27]) == {19, 20, 21, 24, 25, 26})
    check({i for i in t if (p[i] == 1) != (q[i] == 1)} == {21, 24})

    # Each cubic vertex is a triangle of t. Give it an integer name.
    raw_g = cubic(t)
    tri = sorted(raw_g)
    g = nx.relabel_nodes(raw_g, {v: i for i, v in enumerate(tri)})
    recognize(g)
    arcs = {edge(i, j): tuple(sorted(set(tri[i]) & set(tri[j]))) for i, j in g.edges()}
    check(set(arcs.values()) == set(edges))
    mark, = (e for e in arcs if arcs[e] == (19, 27))
    f = field(arcs, p)
    verify(g, f, {mark})
    verify(g, field(arcs, q), set())
    op = Opening(g, mark)
    a, b = [{e for e in arcs if f[e] in (0, k)} for k in (1, 2)]
    start = op.start(a, b)
    check(start == bytes(f[e] for e in op.edges))
    dist = count_named(op, start)[0]
    check(dist == 3)
    print(len(g), "cubic vertices", "mark", mark, "switch distance", dist)

    # Reconstruct the exact target field, with fixed colour, edge index
    # and size specifying a whole component of the current open graph.
    steps = [(1, 35, 13), (2, 0, 31), (3, 1, 40), (2, 0, 37), (1, 35, 26),
             (3, 0, 36), (1, 10, 27), (2, 1, 33), (1, 23, 6), (2, 18, 28),
             (3, 26, 25), (1, 0, 38), (2, 10, 15)]
    current = start
    for fixed, seed, length in steps:
        piece, = (s for s in op.physical(current, fixed) if seed in s)
        check(len(piece) == length)
        current = op.replay(current, fixed, piece)
    target = field(arcs, q)
    check(op.verify(current) and current == bytes(target[e] for e in op.edges))
    check(target[mark] == op.word(current)[0] ^ op.word(current)[1])
    print("exact target after", len(steps), "whole switches")

    # Explore only the six vertices in the closed pentagon neighbourhood.
    allowed = set(t[19]) | {19}
    total = 0
    for k in range(4):
        fixed = {i for i in set(t)-allowed if p[i] == k}
        extensions = []
        for n in range(len(allowed)+1):
            for choice in combinations(sorted(allowed), n):
                marks = fixed | set(choice)
                if not t.subgraph(marks).size():
                    extensions.append(marks)
        maximal = [s for s in extensions if not any(s < z for z in extensions)]
        check(maximal and all(attempt(t, s, g, arcs) == "zero" for s in maximal))
        print(k, "maximal choices", [sorted(s-fixed) for s in maximal])
        total += len(maximal)
    check(total == 9)
    check(attempt(t, {i for i in t if q[i] == 1}, g, arcs) == 1)


if __name__ == "__main__":
    ring()
    window()
