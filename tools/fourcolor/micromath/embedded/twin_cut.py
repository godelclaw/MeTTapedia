"""One change of partner fails at every mark, two changes suffice.

The graph is the dual of a triangulation obtained by replacing five
edges of the seed in local_clock.py. The check enumerates the pairs
independently of the proof by propagation from the two marked vertices.
Only the local data for that proof are exported as packed integers.
"""

from itertools import chain

import networkx as nx

from augment import check, edge, geometry, remainder, short_separators
from site_orbit import UPPER, compare_lean, dual, exchange, packed, rotation_fields


START = 6, 17
FACES = (6, 17, 20, 19, 7), (17, 6, 5, 15, 18)
PAIR = 39446349234604149416588, 99188821323224400947521


def example():
    source = {edge(i, j) for i, row in enumerate(UPPER) for j in row}
    old = {(0, 5), (1, 2), (9, 20), (10, 20), (15, 24)}
    new = {(0, 10), (1, 4), (9, 11), (11, 19), (16, 23)}
    check(old <= source and not source & new)
    resulting = (source - old) | new
    return dual(tuple(sorted(j for i, j in resulting if i == x) for x in range(len(UPPER))))


def certify(g):
    faces = geometry(g)
    check(min(map(faces.degree, faces)) == 5)
    check(short_separators(g, faces) == {(5, (5, 47)): 15})
    full, partners, sites, terminal = exchange(g)
    check(len(full) == 2681 and len(terminal) == 953)
    check(partners[START].has_edge(*PAIR))
    vs = range(len(g))
    slots = [sorted(g[i]) for i in vs]
    fields = [packed((row[t] for row in slots), 6) for t in range(3)]

    def code(k):
        mate = {a: b for e in full[k] for a, b in (e, e[::-1])}
        return packed(slots[i].index(mate[i]) for i in vs)

    def label(h, root):
        side = nx.node_connected_component(h, root)
        return packed((i in side for i in vs), 1)

    data, moves, wins = [], [], []
    for k in PAIR:
        graph = remainder(g, full[k])
        rank = nx.multi_source_dijkstra_path_length(graph, START, weight=None)
        check(set(rank) == set(g) and not nx.has_path(graph, *START))
        cut = sites[k]
        sides = list(nx.connected_components(graph))
        check(len(cut) == 9 and cut == {e for e in full[k] if all(set(e) & s for s in sides)})
        print("cycle lengths", sorted(map(len, sides)), "marks", len(cut))
        data.append((code(k), label(graph, START[0]), packed((rank[i] for i in vs), 5)))
        for x, y in (START, *sorted(cut - {START})):
            h, = partners[x, y][k]
            check(h not in terminal)
            off = remainder(g, full[h])
            check(not nx.has_path(off, x, y))
            moves.append((x, y, code(h), label(off, x)))
            if (x, y) == START:
                check(h in PAIR)
                continue
            def finishes():
                for a, b in sites[h]:
                    for z in set(partners[a, b][h]) & terminal:
                        walk = nx.shortest_path(remainder(g, full[z]), a, b)
                        yield len(walk), a, b, z, walk
            length, a, b, z, walk = min(finishes())
            check(len(set(walk)) == length)
            wins.append((a, b, code(z), length - 1, packed(walk, 6)))
    print("relocations with a two-step finish", len(wins),
          "longest final detour", max(row[3] for row in wins))
    return fields, rotation_fields(g, FACES), list(chain.from_iterable(
        chain.from_iterable(zip(*rows)) for rows in (data, moves, wins)))


if __name__ == '__main__':
    cols, surface, exchange_fields = certify(example())
    compare_lean('LocalTwinMap', cols + surface)
    compare_lean('LocalTwinCut', exchange_fields)
