"""Two connected exchanges can be necessary for a specified even start.

Replay on the two small spherical examples of phase_splice. The unit
of change is one connected component of the symmetric difference of
circuit covers. This is separate from changing a two-colour component
of a proper edge colouring.
"""

from collections import Counter

import networkx as nx

from phase_splice import (HEX, ROWS, check, complement, dual, edge, factors,
                          lengths, paint, ready, replace)


def edges(g):
    return frozenset(edge(i, j) for i, j in g.edges())


def changes(s, t):
    delta = nx.Graph()
    delta.add_edges_from(edges(s) ^ edges(t))
    check(all(d == 2 for _, d in delta.degree()))
    pieces = []
    for v in nx.connected_components(delta):
        flap = edges(delta.subgraph(v))
        check(nx.is_perfect_matching(delta.subgraph(v), flap & edges(s)))
        check(nx.is_perfect_matching(delta.subgraph(v), flap & edges(t)))
        pieces.append(flap)
    return pieces


def mix(s, flap):
    c = nx.Graph()
    c.add_nodes_from(s)
    c.add_edges_from(edges(s) ^ flap)
    check(set(c) == set(s) and all(d == 2 for _, d in c.degree()))
    return c


def start_pair(g, s, h):
    """Choose one alternation per circuit with bc in the first matching if present."""
    x, _, b, c, _, y = h
    first = {edge(x, y)}
    second = first.copy()
    for v in nx.connected_components(s):
        cycle = [edge(i, j) for i, j in nx.find_cycle(s, source=min(v))]
        check(set(cycle) == edges(s.subgraph(v)) and len(cycle) % 2 == 0)
        if edge(b, c) in cycle[1::2]:
            cycle = cycle[1:] + cycle[:1]
        first.update(cycle[::2])
        second.update(cycle[1::2])
    check(nx.is_perfect_matching(g, first) and nx.is_perfect_matching(g, second))
    check(first & second == {edge(x, y)} and first ^ second == edges(s))
    check(not s.has_edge(b, c) or edge(b, c) in first)
    return first


def observe(g, s, h, first, t):
    new = replace(t, h)
    lost = first - edges(new)
    marks = {i for e in lost for i in e}
    check(len(marks) == 2 * len(lost))
    if s.has_edge(h[2], h[3]):
        check(lost <= edges(s) - edges(t))
    odd = []
    for part in nx.connected_components(new):
        check(len(marks & part) % 2 == len(part) % 2)
        if len(part) % 2:
            check(any((i in part) != (j in part) for i, j in lost))
            odd.append(len(part))
    check(ready(g, complement(g, new)) == (not odd))
    paint(g, t, h, new)
    return tuple(sorted(odd))


def run(g, h):
    x, a, b, c, d, y = h
    pool = list(factors(g, x, y))
    starts = [s for s in pool if all(n % 2 == 0 for n in lengths(s))]
    opened = [t for t in pool if not t.has_edge(b, c)]
    goals = [t for t in opened if ready(g, complement(g, replace(t, h)))]
    check(starts and goals)
    distances, hard = Counter(), []
    for s in starts:
        first = start_pair(g, s, h)
        for t in opened:
            observe(g, s, h, first, t)
            if s.has_edge(b, c):
                flap, = [v for v in changes(s, t) if edge(b, c) in v]
                u = mix(s, flap)
                check(edges(u) <= edges(g) and not u.has_edge(b, c))
                observe(g, s, h, first, u)
        direct = [changes(s, t) for t in goals]
        if any(len(v) <= 1 for v in direct):
            distances[min(map(len, direct))] += 1
            continue
        # The target list is exhaustive. None differs by a connected change.
        # Show a legal two-step route as an upper bound as well.
        distances[2] += 1
        check(s.has_edge(b, c))
        for t, pieces in zip(goals, direct):
            check(len(pieces) == 2)
            v, w = sorted(pieces, key=lambda p: edge(b, c) not in p)
            u = mix(s, v)
            check(edge(b, c) in v and not u.has_edge(b, c))
            defect = observe(g, s, h, first, u)
            check(defect and not observe(g, s, h, first, t))
            check(edges(mix(u, w)) == edges(t) == edges(mix(mix(s, w), v)))
            hard.append((len(v), len(w), defect, lengths(replace(t, h))))
    common = 0
    for s in starts:
        for t in goals:
            # Even allowing both phases independently on each starting loop.
            new = replace(t, h)
            stay = nx.intersection(s, new.subgraph(s))
            size = len(nx.max_weight_matching(stay, maxcardinality=True))
            common += int(2 * size == len(stay))
    print("mark", (x, y), "starts/openings/goals", (len(starts), len(opened), len(goals)))
    print("minimum exchanges", sorted(distances.items()), "preserved pairs", common)
    print("first change, second change, odd before, final", sorted(hard))
    return len(opened), len(goals), distances, common


if __name__ == "__main__":
    check(run(dual(ROWS), HEX) == (7, 1, {1: 4, 2: 2}, 0))
    rows = list(ROWS)
    rows[5], rows[6] = (6, 8, 13), (9, 13, 14)
    check(run(dual(tuple(rows)), (7, 16, 19, 18, 10, 6)) == (5, 2, {0: 2, 1: 4, 2: 1}, 4))
