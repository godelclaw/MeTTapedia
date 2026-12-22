"""Check the matching cut and dual path alternatives on the two site fixtures.

Compare the geometric necessity and its proposed converse with actual partners.
A cut or a path between large faces can occur even when a repair exists.
"""

from collections import Counter

import networkx as nx

from augment import check, geometry, remainder
from local_clock import UPPER
from site_orbit import dual, exchange, nonagon


def inspect(g):
    d = geometry(g)
    high = {i for i in d if d.degree(i) >= 7}
    dual_edge = {e["primal"]: (u, v) for u, v, e in d.edges(data=True)}
    full, partners, sites, terminal = exchange(g)
    choices = nx.compose_all(list(partners.values()))
    steps = nx.multi_source_dijkstra_path_length(choices, terminal & set(choices))
    rows, failures = Counter(), Counter()
    for f, marks in sites.items():
        if not marks or f in terminal:
            continue
        immediate = any(h in terminal for e in marks for h in partners[e][f])
        check(immediate == (steps.get(f) == 1))
        sides = list(nx.connected_components(remainder(g, marks)))
        tracks = nx.Graph(dual_edge[e] for e in marks)
        if len(sides) > 1:
            check(len(sides) == 2 and all(len(s) % 2 for s in sides))
            check(len(marks) >= 5 and len(marks) % 2 == 1)
            check(len(marks) != 5 or min(map(len, sides)) == 5)
            check(all((a in sides[0]) != (b in sides[0]) for a, b in marks))
            check(nx.is_connected(tracks) and all(n == 2 for _, n in tracks.degree))
            rows["cut", immediate] += 1
            continue
        check(nx.is_forest(tracks))
        # A single branch missing a high face suffices for a repair.
        forced = False
        for a, b in list(tracks.edges):
            tracks.remove_edge(a, b)
            left = nx.node_connected_component(tracks, a)
            right = nx.node_connected_component(tracks, b)
            check(left.isdisjoint(right))
            forced |= not (left & high and right & high)
            tracks.add_edge(a, b)
        check(not forced or immediate)
        rows["bypass" if forced else "span", immediate] += 1
        if not immediate:
            check(steps[f] == 2)
            failures[tuple(sorted(marks)), tuple(sorted(d.degree(i) for i in tracks))] += 1
    return rows, failures


if __name__ == "__main__":
    for name, g, expected in (("upper", dual(UPPER), (942, 512, 35, 6)),
                              ("nonagon", nonagon(), (644, 505, 74, 0))):
        outcomes, failed = inspect(g)
        keys = [("cut", True), ("bypass", True), ("span", True), ("span", False)]
        check(sum(outcomes.values()) == sum(expected))
        check(tuple(outcomes[k] for k in keys) == expected)
        check(failed[(((47, 48),), (7, 8))] == expected[-1])
        print(name, sorted(outcomes.items()), sorted(failed.items()))
