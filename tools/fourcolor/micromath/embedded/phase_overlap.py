"""Two changes of direction with one or two new gaps on a 54-vertex sphere.

Test the lower bound twice. Enumerate first changes as cycle-space
elements, then test all perfect matchings using the overlap criterion.
For both choices of what happens to the original gap, build a successful
pair of changes and check every incidence.
"""

from collections import Counter
from itertools import combinations, pairwise

from augment import perfect
from four_port import RETURN, TRAPPED, Opening, chart, check, count_named, dual, edge, inputs, nx
from phase_chord import network, verify


# Upper rows of a triangulation reached by four diagonal flips from ORBIT.
ROWS = (
    (1, 2, 3, 6, 7, 8), (2, 3, 4, 5), (5, 7, 13, 14), (4, 6, 9, 10),
    (5, 9, 11, 12), (11, 13), (8, 10, 16, 17, 18, 25), (8, 14, 15),
    (15, 16), (10, 12, 20), (18, 19, 20), (12, 13, 21, 22), (20, 21),
    (14, 22), (15, 22, 23, 24), (16, 23), (23, 25), (18, 25, 26, 27),
    (19, 27), (20, 21, 22, 27, 28), (21,), (22,), (24, 28), (24, 25),
    (25, 26, 28), (26,), (27, 28), (28,), ())
MARK = (28, 34)
MASKS = (1254463066954383689056436, 689802780267059277372426)
DIRECTIONS = (1, 2, 3)


def first_changes(free, fixed):
    """Solve the boundary equation on disjoint cycles and isolated vertices."""
    odd = set()
    for i, j in fixed:
        odd ^= {i, j}
    changes = [fixed]
    for comp in nx.connected_components(free):
        ends = sorted(comp & odd)
        if len(ends) % 2:
            return
        if len(comp) == 1:
            continue
        cycle = {edge(i, j) for i, j in free.subgraph(comp).edges}
        check(len(cycle) == len(comp))
        path = set()
        for x, y in zip(ends[::2], ends[1::2], strict=True):
            for i, j in pairwise(nx.shortest_path(free, x, y)):
                path ^= {edge(i, j)}
        # The difference of any two solutions is empty or the whole cycle.
        changes = [change ^ add for change in changes for add in (path, cycle ^ path)]
    yield from changes


def direct(g, f):
    counts = Counter()
    seen = set()
    for a in DIRECTIONS:
        free = network(g, f, a)
        for k in (0, 1):
            for new in combinations([e for e in f if f[e] == a], k):
                for keep in (False, True):
                    fixed = set(new) if keep else set(new) | {MARK}
                    holes = set(new) | ({MARK} if keep else set())
                    for change in first_changes(free, fixed):
                        h = {e: x ^ a if e in change else x for e, x in f.items()}
                        verify(g, h, holes)
                        seen.add((a, frozenset(change)))
                        counts[keep, k, a] += 1
                        for b in DIRECTIONS:
                            if b == a:
                                continue
                            tracks = network(g, h, b)
                            # Each component must pair all incident gap ends.
                            check(any(sum(i in c for e in holes for i in e) % 2
                                      for c in nx.connected_components(tracks)))
    check(sum(counts.values()) == len(seen))
    return [[counts[keep, k, a] for a in DIRECTIONS]
            for keep in (True, False) for k in (0, 1)]


def reconstruct(g, f, m, rest, a):
    b = next(x for x in DIRECTIONS if x != a)
    h = {e: (0 if e in m else a) ^ (0 if v in (0, a) else b)
         for e, v in f.items()}
    new = {e for e in m if f[e] == a}
    check(len(new) == 2)
    verify(g, h, new | (m & {MARK}))
    target = dict.fromkeys(m, b)
    for cycle in nx.cycle_basis(rest):
        check(len(cycle) % 2 == 0)
        for j, v in enumerate(cycle):
            target[edge(cycle[j-1], v)] = a if j % 2 == 0 else a ^ b
    verify(g, target, set())
    check({f[e] ^ h[e] for e in f} <= {0, a})
    check({h[e] ^ target[e] for e in f} <= {0, b})
    return a, b, sorted(new)


def matching_test(g, f):
    count, samples = Counter(), {}
    total = 0
    for m in perfect(g, set(g)):
        total += 1
        check(Counter(i for e in m for i in e) == Counter(list(g)))
        sizes = Counter(f[e] for e in m)
        a = min(DIRECTIONS, key=lambda x: sizes[x])
        cost = sizes[a]
        if cost > 2:
            continue
        rest = g.copy()
        rest.remove_edges_from(m)
        check(all(rest.degree[i] == 2 for i in g))
        even, keep = nx.is_bipartite(rest), MARK in m
        count[keep, cost, even] += 1
        if even and keep not in samples:
            samples[keep] = reconstruct(g, f, m, rest, a)
    check(total == 3901 and set(samples) == {True, False})
    check(count == {(True, 0, False): 7, (True, 1, False): 24,
                    (False, 1, False): 36, (True, 2, False): 43,
                    (False, 2, False): 45, (True, 2, True): 14,
                    (False, 2, True): 17})
    return total, count, samples


def turn(g, mark, m, cycle):
    """Exchange one alternating circuit and trace all affected pieces."""
    check(len(cycle) == len(set(cycle)) and len(cycle) % 2 == 0)
    arcs = [edge(i, j) for i, j in pairwise(cycle + cycle[:1])]
    check(mark in arcs and mark in m)
    check(all(g.has_edge(*e) and (e in m) != (arcs[k-1] in m)
              for k, e in enumerate(arcs)))
    chosen = m ^ set(arcs)
    check(nx.is_perfect_matching(g, chosen))
    rest = g.copy()
    rest.remove_edges_from(chosen)
    joined = nx.node_connected_component(rest, mark[0])
    check(set(cycle) <= joined)
    check(nx.is_bipartite(rest))
    target = dict.fromkeys(chosen, 1)
    for loop in nx.cycle_basis(rest):
        for i, v in enumerate(loop):
            target[edge(loop[i-1], v)] = 2 + i % 2
    verify(g, target, set())
    return len(cycle), len(joined)


def turns():
    cases = (
        (ROWS, MARK, MASKS, ((28, 16, 12, 7, 1, 0, 6, 8, 15, 17, 31, 34),
                             (28, 34, 31, 33, 32, 35, 11, 9, 18, 15, 17, 16))),
        (RETURN, (1, 3), TRAPPED, ((1, 6, 7, 15, 18, 21, 41, 17, 16, 14, 11, 3),
                                   (1, 0, 5, 7, 15, 18, 8, 9, 10, 33, 12, 13, 11, 3))))
    for rows, mark, masks, ways in cases:
        g = dual(rows)
        chart(g, mark, [5, 5])
        matching = inputs(g, masks)
        Opening(g, mark).start(*matching)
        print("alternating circuit and joined loop", mark,
              [turn(g, mark, m, c) for m, c in zip(matching, ways, strict=True)])


def replay():
    g = dual(ROWS)
    chart(g, MARK, [5, 5])
    check(len(g) == 54)
    op = Opening(g, MARK)
    start = op.start(*inputs(g, MASKS))
    f = dict(zip(op.edges, start, strict=True))
    f[MARK] = 0
    verify(g, f, {MARK})
    counts = direct(g, f)
    print("first changes, keep then move, zero then one new gap", counts)
    check(counts == [[4, 16, 4], [72, 112, 64], [0, 0, 0], [32, 112, 0]])
    total, count, samples = matching_test(g, f)
    print("perfect matchings", total, "by retention, min cost and parity", count)
    print("positive witnesses by retention", samples)
    # This restriction on two layers says nothing against longer exchanges.
    steps = count_named(op, start)[0]
    print("ordinary four-port distance", steps)
    check(steps == 4)
    turns()


if __name__ == "__main__":
    replay()
