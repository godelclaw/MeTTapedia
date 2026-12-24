"""Two alternating circuits cooperate through the actual exterior.

Each circuit by itself gives a perfect matching with odd loops left
over. Exchanging both at once lets two different conflicts pair their
ends. Restore the second matching along actual overlapping walks.
"""

from itertools import pairwise

from four_port import Opening, RETURN, TRAPPED, chart, check, dual, edge, inputs, nx
from phase_chord import verify
from phase_overlap import ROWS, MARK, MASKS
from phase_pairs import PAIRINGS


def circuit(g, f, route):
    check(len(route) == len(set(route)) and len(route) >= 4)
    arcs = [edge(i, j) for i, j in pairwise(route + route[:1])]
    check(all(g.has_edge(*e) and (e in f) != (arcs[k-1] in f)
              for k, e in enumerate(arcs)))
    return set(arcs)


def trace(g, f, h, arcs):
    m = f ^ arcs
    check(nx.is_perfect_matching(g, m))
    # Cut the old loops and put back old matching edges on the circuits.
    r = g.copy()
    r.remove_edges_from(f | arcs)
    r.add_edges_from(f & arcs)
    check(all(r.degree[i] == 2 for i in g))
    check({edge(i, j) for i, j in r.edges} == {edge(i, j) for i, j in g.edges} - m)
    groups = sorted(nx.connected_components(r), key=min)
    comp = {v: min(c) for c in groups for v in c}
    common = sorted(m & h)
    for c in groups:
        check(len(c) % 2 == sum(i in c for e in common for i in e) % 2)
    return r, m, common, comp, sorted(map(len, groups))


def repair(rows, mark, masks, first, second):
    g = dual(rows)
    chart(g, mark, [5, 5])
    f, h = inputs(g, masks)
    Opening(g, mark).start(f, h)
    check(set(first).isdisjoint(second))
    x, y = (circuit(g, f, path) for path in (first, second))
    check(mark in x)
    left, right = (trace(g, f, h, c)[-1] for c in (x, y))
    check(all(any(n % 2 for n in group) for group in (left, right)))
    r, m, common, comp, together = trace(g, f, h, x | y)
    check(set(common) == h & ((x | y) - f))
    check(all(n % 2 == 0 for n in together))
    internal = [(i, j) for i, j in common if comp[i] == comp[j]]
    crossed = [(i, j) for i, j in common if comp[i] != comp[j]]
    check(len(crossed) == 2)
    tips = crossed[0] + crossed[1]
    fits = [pairs for pairs in PAIRINGS
            if all(comp[tips[i]] == comp[tips[j]] for i, j in pairs)]
    check(fits and PAIRINGS[0] not in fits)
    # Choose one joint pairing, then add all walks modulo two.
    new = h - m
    paths = internal + [(tips[i], tips[j]) for i, j in fits[0]]
    used = 0
    for i, j in paths:
        for u, v in pairwise(nx.shortest_path(r, i, j)):
            new ^= {edge(u, v)}
            used += 1
    check(nx.is_perfect_matching(g, new) and new.isdisjoint(m))
    verify(g, {e: 1 if e in m else 2 if e in new else 3
               for e in (edge(i, j) for i, j in g.edges)}, set())
    print(mark, "individual loops", left, right, "together", together,
          "crossed", crossed, "joined", paths, "traversals", used)
    return left, right, together


def replay():
    a = repair(ROWS, MARK, MASKS,
               [16, 17, 31, 34, 28, 27, 30, 29, 20, 13, 14, 12],
               [23, 42, 51, 52, 53, 43, 41, 22])
    b = repair(RETURN, (1, 3), TRAPPED,
               [1, 3, 11, 14, 16, 17, 41, 21, 23, 22, 19, 27, 25, 24, 26, 31, 33, 10, 2, 0],
               [48, 46, 47, 49, 40, 39])
    check(a[-1] == [18, 36] and b[-1] == [8, 44])


if __name__ == "__main__":
    replay()
