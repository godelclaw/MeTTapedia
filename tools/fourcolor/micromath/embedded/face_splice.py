"""Join the two fields before and after a single whole exchange.

At the same locked edge, the singleton cut forbids an entire row.
A cut of six faces admits exactly one alignment of the two palettes.
"""

from collections import Counter
from itertools import permutations

from face_rotation import integrate, read_faces
from four_port import (RETURN, TRAPPED, Opening, check, compare_lean, count_named,
                       dual,
                       inputs, nx, packed)


def forbidden(d, p, q, sites):
    return {(q[i], p[j]) for i in sites for j in d[i] if j not in sites}


def alignments(table):
    return [s for s in permutations(range(4)) if all(s[i] != j for i, j in table)]


def splice_exists(d, x, y, p, q):
    """Both gaps have ends x and y. Force every neighbour of a new conflict."""
    for order in permutations(range(4)):
        for u, v in ((x, y), (y, x)):
            sites = [u]
            for i in sites:
                for j in d[i]:
                    if order[q[i]] == p[j] and j not in sites:
                        sites.append(j)
            if v not in sites:
                result = {i: order[q[i]] if i in sites else p[i] for i in d}
                check(all(result[i] != result[j] for i, j in d.edges))
                return True
    return False


def distances(d, op, start):
    """Keep the original field on one side. Move only the second field."""
    steps, states, arcs = count_named(op, start)
    check(steps is None and len(states) == 36 and arcs == 168)
    graph = nx.DiGraph()
    graph.add_nodes_from(states)
    total = 0
    fields = {}
    for t in states:
        x, y, fields[t] = integrate(d, op, t)
        check((x, y) == (0, 3))
        for fixed, part, w in op.moves(t):
            check(w in states and w == op.replay(t, fixed, part))
            graph.add_edge(t, w)
            total += 1
    check(total == arcs and nx.is_strongly_connected(graph))
    costs, uniform = Counter(), Counter()
    for t, p in fields.items():
        dist = nx.single_source_shortest_path_length(graph, t)
        cost = min(dist[w] for w, q in fields.items() if splice_exists(d, 0, 3, p, q))
        costs[cost] += 1
        if len(set(op.word(t))) == 1:
            uniform[cost] += 1
    print("minimum switches before splicing", sorted(costs.items()),
          "uniform arms", sorted(uniform.items()))
    check(costs == {0: 12, 1: 18, 3: 6} and uniform == {1: 12})


def replay():
    g = dual(RETURN)
    d = read_faces(g)
    op = Opening(g, (1, 3))
    start = op.start(*inputs(g, TRAPPED))
    x, y, p = integrate(d, op, start)
    names, depth = op.labels(start, 1)
    part, = (c for c in op.physical(start, 1)
             if 0 in {i for k in c for i in op.edges[k]})
    moved = op.replay(start, 1, part)
    check(not op.verify(moved))
    a, b, q = integrate(d, op, moved)
    check((a, b) == (x, y) == (0, 3))
    check(forbidden(d, p, q, {x}) == {(0, i) for i in range(4)})
    order = (3, 0, 1, 2)
    sites = [x]
    for i in sites:
        for j in d[i]:
            if p[j] == order[q[i]] and j not in sites:
                sites.append(j)
    check(set(sites) == {0, 1, 2, 4, 5, 6})
    table = forbidden(d, p, q, sites)
    check(len(table) == 10 and alignments(table) == [order])
    result = {i: order[q[i]] if i in sites else p[i] for i in d}
    check(all(result[i] != result[j] for i, j in d.edges))
    print("forbidden", sorted(table), "unique permutation", order)
    distances(d, op, start)
    return [op.slots(start), op.slots(moved), names, depth,
            packed(p[i] for i in range(len(d))), packed(q[i] for i in range(len(d))),
            sum(1 << i for i in sites)]


if __name__ == "__main__":
    compare_lean("LocalPortPushSplice", replay())
