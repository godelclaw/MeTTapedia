"""When a one-pair repair must release edges of the original matching."""

from collections import Counter

import networkx as nx

from augment import check, edge, perfect, remainder, state, twenty_graph


STARTS = (
    {(0, 5), (2, 9), (3, 4), (6, 17), (7, 8), (10, 23), (12, 16), (13, 14),
     (15, 18), (19, 20), (21, 22), (24, 26), (25, 34), (27, 30), (28, 29),
     (31, 33), (32, 35)},
    {(0, 5), (1, 4), (2, 9), (6, 7), (8, 21), (10, 11), (12, 16), (13, 14),
     (15, 18), (17, 20), (19, 22), (24, 26), (25, 34), (27, 29), (28, 35),
     (30, 31), (32, 33)},
)


def ends(m):
    return {i for e in m for i in e}


def feasible(g, m, b, region):
    if not m & b <= region:
        return False
    editable = nx.Graph()
    editable.add_nodes_from(g)
    editable.add_edges_from(region - b)
    demand = set(g) - ends(m - b)
    return all(len(c & demand) % 2 == 0 for c in nx.connected_components(editable))


def check_regions(g, m, b, h):
    # Independent reference, every full matching avoiding b.
    completions = list(perfect(h, set(g)))
    split = 0
    x, y = sorted(set(g) - ends(m))
    for k in completions:
        check(not (b & k) and nx.is_perfect_matching(g, k))
        changes = m ^ k
        check(feasible(g, m, b, changes))
        for e in changes:
            smaller = changes - {e}
            check(feasible(g, m, b, smaller) == any(
                (m ^ alt) <= smaller for alt in completions))
        paths = nx.Graph()
        paths.add_nodes_from(g)
        paths.add_edges_from(changes - b)
        if not nx.has_path(paths, x, y):
            split += 1
            if len(m & b) == 1:
                (e,) = m & b
                check(any(nx.has_path(paths, x, u) and nx.has_path(paths, y, v)
                          for u, v in (e, e[::-1])))
        paths.add_edges_from(m & b)
        check(nx.has_path(paths, x, y))
    return split


def inspect(g, m, cost, failures):
    p = state(g, m)
    check(nx.is_connected(remainder(g, m)))
    exposed = set(g) - ends(m)
    forced = {edge(i, j) for i, j in g.edges if p[i] == p[j]}
    check(len(exposed) == 2 and forced <= m and len(forced) == 12)
    # Check every completion at these signs that could tie or beat m.
    loose = set(g) - ends(forced)
    check(not list(perfect(g, loose)))
    choices = [forced | opt for i in loose for j in loose if i < j
               for opt in perfect(g, loose - {i, j})]
    check(choices == [m])

    disjoint = Counter()
    viable = Counter()
    split = 0
    for b in perfect(g, set(g)):
        shared = m & b
        h = remainder(g, b)
        check(set(dict(h.degree()).values()) == {2})
        parts = list(nx.connected_components(h))
        demand = exposed | ends(shared)
        check(demand == set(g) - ends(m - b))
        ok = all(len(c & demand) % 2 == 0 for c in parts)
        check(ok == nx.is_bipartite(h))
        if not shared:
            disjoint[tuple(sorted(map(len, parts)))] += 1
            check(not ok and all(len(c & exposed) == len(c) % 2 for c in parts))
        if ok:
            viable[len(shared)] += 1
            if len(shared) == cost:
                split += check_regions(g, m, b, h)
                state(g, b)
    check(disjoint == failures and sum(viable.values()) == 108 and min(viable) == cost)
    check(split > 0)
    print("exposed", sorted(exposed), "disjoint cycle sizes", dict(disjoint),
          "minimum overlap", cost, "witnesses at minimum", viable[cost],
          "split repairs", split)


if __name__ == "__main__":
    graph, _, _ = twenty_graph()
    inspect(graph, STARTS[0], 1, {(9, 27): 3, (15, 21): 1})
    inspect(graph, STARTS[1], 2, {(11, 25): 2, (9, 27): 2})
