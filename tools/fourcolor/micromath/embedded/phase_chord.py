"""Try one extra zero, then a single simultaneous repair.

All arc choices use real edge components. At the second stage we
compute and apply the actual shared change before checking every
incidence. The search here allows one simple return at the first
stage. It makes no claim about arbitrary intermediate fields.
"""

from collections import Counter
from itertools import pairwise

from four_port import (ORBIT, RETURN, SPARE, TRAPPED, Opening, chart, check,
                       count_named, dual, edge, inputs, normal, nx)
from phase_pairs import PAIRINGS


def network(g, field, a):
    h = nx.Graph()
    h.add_nodes_from(g)
    h.add_edges_from(e for e, value in field.items() if value not in (0, a))
    check(all(h.degree[i] in (0, 2) for i in g))
    return h


def add(field, path, a):
    for i, j in pairwise(path):
        field[edge(i, j)] ^= a


def verify(g, field, holes):
    check(set(field) == {edge(i, j) for i, j in g.edges})
    check({e for e, value in field.items() if not value} == holes)
    for i in g:
        x, y, z = (field[edge(i, j)] for j in g[i])
        check(x ^ y ^ z == 0)
        if not holes:
            check({x, y, z} == {1, 2, 3})


def chords(op, t):
    g = op.g
    check(not op.verify(t))
    field = dict(zip(op.edges, t, strict=True))
    field[op.mark] = 0
    verify(g, field, {op.mark})
    for a in (1, 2, 3):
        h = network(g, field, a)
        for chord in op.edges:
            if field[chord] != a:
                continue
            u, v = chord
            for arc in nx.all_simple_paths(h, u, v):
                changed = field.copy()
                add(changed, arc + [u], a)
                verify(g, changed, {op.mark, chord})
                ends = op.mark + chord
                for b in (1, 2, 3):
                    r = network(g, changed, b)
                    label = {i: min(c) for c in nx.connected_components(r) for i in c}
                    names = [label[i] for i in ends]
                    possible = [p for p in PAIRINGS if all(names[i] == names[j] for i, j in p)]
                    check(bool(possible) == all(n % 2 == 0 for n in Counter(names).values()))
                    if not possible:
                        continue
                    walks = [nx.shortest_path(r, ends[i], ends[j]) for i, j in possible[0]]
                    result = changed.copy()
                    result[op.mark] = result[chord] = b
                    for path in walks:
                        add(result, path, b)
                    verify(g, result, set())
                    yield len(arc), chord, a, b, PAIRINGS[0] not in possible, arc, walks


def replay():
    g, m = dual(RETURN), (1, 3)
    chart(g, m, [5, 5])
    op = Opening(g, m)
    start = op.start(*inputs(g, TRAPPED))
    steps, states, arcs = count_named(op, start)
    check(steps is None and (len(states), arcs) == (36, 168))
    fix, = chords(op, start)
    check(fix[:5] == (22, (9, 10), 2, 1, True))
    print("locked opening", fix)
    # Quantify over all starts in this closed class, up to renaming.
    ways = {s: len(list(chords(op, s))) for s in {normal(w) for w in states}}
    check(sorted(ways.values()) == [0, 1, 2, 3, 3, 3])
    stuck, = [s for s in ways if ways[s] == 0]
    check(op.word(stuck) == (1, 1, 3, 3))
    check(any(ways[normal(w)] for _, _, w in op.moves(stuck)))
    print("no single simple return", hex(op.slots(stuck)), "one prior switch suffices")

    # The repeated arm colour is a legal direction even though it
    # does not define a perfect matching containing the original mark.
    for name, rows, mark, masks, expected in (
        ("pivot", ORBIT, (35, 37), (834762772814806132069921, 1257090704187621778942218),
         (8, (15, 16), 3, 1, True)),
        ("five switches", SPARE, (24, 41), (6518717574792658724914, 104197052733075100029249),
         (16, (34, 37), 3, 2, True)),
    ):
        g = dual(rows)
        op = Opening(g, mark)
        t = op.start(*inputs(g, masks))
        options = sorted(chords(op, t))
        check(options[0][:5] == expected)
        if name == "five switches":
            check(len(options) == 1 and count_named(op, t)[0] == 5)
        print(name, options[0])


if __name__ == "__main__":
    replay()
