"""A two-cycle control for the one-fault construction.

Dual of a triangulation generated with plantri (Brinkmann and McKay).
The two cycles and a perfect matching specify the entire graph.
"""
from itertools import pairwise, product

import networkx as nx

from augment import check, edge, geometry, remainder, short_separators, state

SMALL = (6, 12, 13, 7, 2)
LARGE = (1, 5, 11, 20, 21, 29, 30, 22, 23, 14, 15, 24, 31, 34, 35, 33,
         28, 27, 19, 10, 4, 9, 17, 18, 26, 32, 25, 16, 8, 3, 0)
PAIRS = {(0, 2), (1, 4), (3, 9), (5, 6), (7, 14), (8, 15), (10, 18),
         (11, 19), (12, 21), (13, 22), (16, 17), (20, 28), (23, 31),
         (24, 25), (26, 27), (29, 33), (30, 34), (32, 35)}


def alternate(cycle, x):
    """Match the remaining path after removing x."""
    cut = cycle.index(x)
    rest = cycle[cut+1:] + cycle[:cut]
    return {edge(u, v) for u, v in zip(rest[::2], rest[1::2])}


def main():
    g = nx.Graph(sorted(PAIRS))
    for cycle in (SMALL, LARGE):
        g.add_edges_from(pairwise(cycle + cycle[:1]))
    check(nx.is_perfect_matching(g, PAIRS))
    check(set(short_separators(g, geometry(g))) == {(5, (5, 31))})
    h = remainder(g, PAIRS)
    mate = {x: y for e in PAIRS for x, y in (e, e[::-1])}
    failures, winners = 0, []
    for x in SMALL:
        y = mate[x]
        check(y in LARGE)
        for a, b in product(h[x], h[y]):
            dropped = {edge(x, y), edge(a, mate[a]), edge(b, mate[b])}
            m = (PAIRS - dropped) | {edge(x, a), edge(y, b)}
            check(nx.is_matching(g, m) and len(m) == 17)
            check(not nx.is_bipartite(remainder(g, m)))
            failures += 1
        e = edge(x, y)
        partner = {e} | alternate(SMALL, x) | alternate(LARGE, y)
        check(nx.is_perfect_matching(g, partner) and partner & PAIRS == {e})
        if nx.is_bipartite(remainder(g, partner)):
            state(g, partner)
            winners.append(e)
    check(failures == 20 and sorted(winners) == [(0, 2), (7, 14)])
    print(failures, 'failed local surgeries, terminal partners at', sorted(winners))


if __name__ == '__main__':
    main()
