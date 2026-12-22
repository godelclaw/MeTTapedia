"""Check joint parity selection against all terminal matchings on the two hard starts."""

from collections import Counter

import networkx as nx

from augment import check, edge, perfect, remainder, twenty_graph
from pair_complement import STARTS, ends


def even(vertices, edges, demand):
    """XOR the demands inside each connected component, including isolated vertices."""
    group = {i: i for i in vertices}

    def root(i):
        while group[i] != i:
            i = group[i]
        return i

    for u, v in edges:
        group[root(u)] = root(v)
    return all(c % 2 == 0 for c in Counter(root(i) for i in demand).values())


def tests(g, m, region):
    locked = m - region
    demand = set(g) - ends(locked)
    spare = {edge(i, j) for i, j in g.edges} - locked
    ordered = sorted(region)
    first, second = False, False
    for mask in range(1 << len(ordered)):
        t = {e for i, e in enumerate(ordered) if mask >> i & 1}
        quiet = even(g, t, demand)
        if not quiet and second:
            continue
        alternate = even(g, spare - t, set(g))
        if quiet and alternate:
            return True, True
        first |= quiet
        second |= alternate
    return False, first and second


def inspect(g, m, matchings, targets, shortest):
    costs = sorted((len(k ^ m), sorted(k ^ m)) for k in targets)
    length, edges = costs[0]
    check(length == shortest)
    chosen = set(edges)
    # A strict move from rank two has to finish. Check all ways of
    # taking one edge away from a smallest possible support.
    # A perfect matching alone is cheaper. On this five-edge
    # augmentation both tests pass separately, never at the same T.
    cheap = min((len(k ^ m), sorted(k ^ m)) for k in matchings)
    check(cheap[0] == 5 and tests(g, m, set(cheap[1])) == (False, True))
    check(not any((k ^ m) <= set(cheap[1]) for k in targets))
    for a in [chosen] + [chosen - {e} for e in edges]:
        expected = any((k ^ m) <= a for k in targets)
        both, _ = tests(g, m, a)
        check(both == expected and expected == (a == chosen))
    x, y = sorted(set(g) - ends(m))
    # Stronger test. Keep every demand in a single complementary cycle.
    one_cycle = []
    for b in targets:
        c = nx.node_connected_component(remainder(g, b), x)
        if y in c and ends(b & m) <= c:
            check(all((i in c) == (j in c) for i, j in m))
            one_cycle.append((len(c), len(b & m)))
    print("exposed", x, y, "matching only", cheap[0], "terminal", length,
          "one-cycle choices", len(one_cycle),
          "smallest cycle and overlap", min(one_cycle))
    return len(one_cycle), min(one_cycle)


if __name__ == "__main__":
    graph, _, _ = twenty_graph()
    all_matchings = list(perfect(graph, set(graph)))
    completions = [k for k in all_matchings if nx.is_bipartite(remainder(graph, k))]
    check(len(all_matchings) == 283 and len(completions) == 108)
    check(inspect(graph, STARTS[0], all_matchings, completions, 13) == (42, (36, 1)))
    check(inspect(graph, STARTS[1], all_matchings, completions, 11) == (46, (30, 3)))
