"""Two facial examples and one incompatible path across an unpinned region.

Masks index cubic edges in sorted order. Generate all partners of the
specified matching at the specified edge in two ways. Check the full
witness, the complementary circuits and the paths on both sides.
"""

from itertools import product

import networkx as nx

from augment import check, edge, geometry, perfect, remainder, short_separators
from four_port import RETURN, dual, inputs
from phase_exit import ROWS


def examine(rows, mask, mark, expected):
    g = dual(rows)
    d = geometry(g)
    check(set(short_separators(g, d)) == {(5, (5, len(g)-5))})
    links = {e["primal"]: (u, v) for u, v, e in d.edges(data=True)}
    incident = {x: set() for x in g}
    for (x, y), pair in links.items():
        incident[x].update(pair)
        incident[y].update(pair)
    check(all(len(t) == 3 for t in incident.values()))
    x, y = mark
    s, = incident[x] - set(links[mark])
    t, = incident[y] - set(links[mark])
    f, = inputs(g, [mask])
    check(nx.is_perfect_matching(g, f) and mark in f)
    c = remainder(g, f)
    fixed = nx.node_connected_component(c, x) | nx.node_connected_component(c, y)
    check(not nx.has_path(c, x, y))
    spares = [q for q in nx.connected_components(c) if not q & fixed]

    def opposite(v):
        mate, = [e for e in f if v in e]
        corner, = incident[v] - set(links[mate])
        return corner

    facial = all(len({opposite(v) for v in q}) == 1 for q in spares)
    partners = [frozenset(h | {mark}) for h in perfect(c, set(g) - {x, y})]
    check(partners and len(set(partners)) == len(partners))
    r = nx.Graph()
    r.add_nodes_from(d)
    r.add_edges_from(links[e] for e in f)
    region = {u: min(q) for q in nx.connected_components(r) for u in q}
    pins = {region[v] for v in (*links[mark], s, t)}
    free = sorted(set(region.values()) - pins)
    check(len(pins) == 3 and len(free) == len(spares))
    check(facial == (sum(region[u] in free for u in d) == len(free)))

    def decode(h):
        bits = {s: 0}
        for u, v in nx.bfs_edges(d, s):
            bits[v] = bits[u] ^ int(d[u][v]["primal"] not in h)
        check(bits[t] == 0 and all(bits[v] == 1 for v in links[mark]))
        return bits

    start = decode(partners[0])
    rebuilt, possible = set(), set()
    outcomes = {}
    for values in product([0, 1], repeat=len(free)):
        flip = dict(zip(free, values, strict=True))
        bits = {v: start[v] ^ flip.get(region[v], 0) for v in d}
        h = frozenset(e for e, (u, v) in links.items() if bits[u] == bits[v])
        check(nx.is_perfect_matching(g, h) and h & f == {mark} and decode(h) == bits)
        rebuilt.add(h)
        zero = frozenset(v for v in d if bits[v] == 0)
        possible.update(zero)
        z = remainder(g, h)
        wins = nx.is_bipartite(z)
        check(wins == nx.has_path(z, x, y) == nx.has_path(d.subgraph(zero), s, t))
        if wins:
            third = next(perfect(z, set(g)))
            check(not h & third and nx.is_perfect_matching(g, third))
        outcomes[zero] = wins
    check(rebuilt == set(partners) and len(rebuilt) == 2**len(free))
    check(facial == (frozenset(possible) in outcomes))
    # Open the spare circuits of just one pair. This has exactly the
    # same edges as the union over every partner.
    shared = frozenset.intersection(*partners)
    for h in partners:
        check(shared == {e for e in h if set(e) <= fixed})
    opened = remainder(g, shared)
    result = len(partners), sum(outcomes.values()), facial, nx.has_path(opened, x, y)
    check(result == expected)
    if facial:
        check(result[-1] == outcomes[frozenset(possible)] == any(outcomes.values()))
    else:
        # The two mixed requirements are individually attainable.
        path = [14, 18, 19, 27, 21, 17]
        check((s, t) == (path[0], path[-1]) and nx.is_simple_path(d.subgraph(possible), path))
        check(region[27] == region[21] and region[27] in free and start[27] != start[21])
        check(all((27 in z) != (21 in z) for z in outcomes))
        check(nx.is_simple_path(opened, [19, 27, 43, 45, 47, 49, 50, 44, 22]))
        check(not any(outcomes.values()))
    print(len(g), "vertices, mark", mark, "partners, ready, facial, open path", result)


if __name__ == "__main__":
    examine(RETURN, 7203611931286547801377, (3, 11), (2, 1, True, True))
    examine(ROWS, 343647319809024315852698145, (47, 59), (4, 2, True, True))
    examine(ROWS, 2554357553735827735504390290, (3, 4), (4, 0, True, False))
    examine(RETURN, 7168591382066368119954, (19, 22), (2, 0, False, True))
