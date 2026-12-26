"""An interior exchange for which all pointwise copies fail.

Two reachable colourings have the same six boundary colours. A
single Kempe exchange of two vertices changes the obstructing side.
Even after an arbitrary renaming of one field, choosing between
the two proposed colours at each site cannot restore the centres.

Keep the alternating boundary bits but free the other bit everywhere.
A change of one interior bit is impossible. A change of two suffices
if it reaches outside the original disagreement.
"""

from collections import Counter
from itertools import combinations, permutations

import networkx as nx

from augment import check, geometry, short_separators
from site_orbit import dual


ROWS = ((1, 2, 3, 6, 7), (2, 3, 4, 5), (5, 7, 9, 11, 12), (4, 6, 8),
        (5, 8, 10, 13, 14, 15), (9, 10), (7, 8, 16), (11, 16), (13, 16, 17, 18),
        (10, 12, 19), (15, 19), (12, 16, 18), (17, 18, 19, 20, 21), (14, 17, 22),
        (15, 22, 23), (19, 20, 23, 26, 27), (18,), (18, 21, 22, 24, 25), (), (20,),
        (21, 27), (25, 27), (23, 24), (24, 26), (25, 26), (26, 27), (27,), ())
TOP, BOTTOM = 6, 16
Z = (8, 3, 0, 7, 11, 18)
P = "210323-102121103-23020310321"
Q = "213320-102121103-23020310321"
FINISHES = ("2031213102301301223020130123", "2301023123121123003202312301")


def read(word, graph):
    p = {i: int(c) for i, c in enumerate(word) if c != "-"}
    check(len(word) == len(ROWS) and set(p) == set(graph))
    check(set(p.values()) <= set(range(4)) and all(p[x] != p[y] for x, y in graph.edges()))
    return p


def check_geometry():
    d = nx.Graph((i, j) for i, row in enumerate(ROWS) for j in row)
    check(nx.check_planarity(d)[0] and d.size() == 3*len(d) - 6)
    check(Counter(dict(d.degree()).values()) == {5: 22, 7: 2, 8: 4})
    check(set(d[TOP]) == set(Z[:4]) | {BOTTOM})
    check(set(d[BOTTOM]) == set(Z[3:] + Z[:1]) | {TOP})
    check(all(d.has_edge(Z[i-1], Z[i]) for i in range(6)))
    g = dual(ROWS)
    data = geometry(g)
    check(len(g) == 52 and nx.is_isomorphic(d, data))
    check(short_separators(g, data) == {(5, (5, 47)): 22})
    return d, d.subgraph(set(d) - {TOP, BOTTOM}).copy()


def copy(h, p, q, order, a, b):
    """The least set forced to take the renamed proposal for centres a,b."""
    banned = {u: set() for u in h}
    for i in Z[:4]:
        banned[i].add(a)
    for i in Z[3:] + Z[:1]:
        banned[i].add(b)
    take = {i for i in h if p[i] in banned[i]}
    todo = list(take)
    while todo:
        i = todo.pop()
        for j in h[i]:
            if j not in take and order[q[i]] == p[j]:
                take.add(j)
                todo.append(j)
    r = {i: order[q[i]] if i in take else p[i] for i in h}
    check(all(r[u] != r[v] for u, v in h.edges()))
    return all(r[i] not in banned[i] for i in h)


def ones(h, p):
    return {i for i in h if p[i] % 2}


def status(h, b):
    """Each bipartite component is free up to reversal."""
    zero, one = h.subgraph(set(h) - b), h.subgraph(b)
    if not nx.is_bipartite(zero) or not nx.is_bipartite(one):
        return "odd"

    def opposed(t, i, j):
        lengths = nx.single_source_shortest_path_length(t, Z[i])
        return lengths.get(Z[j], 0) % 2 == 1

    left = opposed(zero, 0, 2) and opposed(zero, 0, 4)
    right = opposed(one, 3, 1) and opposed(one, 3, 5)
    check(not (left and right))
    return "left" if left else "right" if right else "fill"


def main():
    d, h = check_geometry()
    p, q = read(P, h), read(Q, h)
    for r in p, q:
        check(tuple(r[i] for i in Z) == (0, 3, 2, 1, 2, 3))
    component = nx.node_connected_component(h.subgraph([i for i in h if p[i] in (0, 3)]), 2)
    check(component == {2, 5})
    check(q == {i: p[i] ^ (3 if i in component else 0) for i in h})
    for order in permutations(range(4)):
        for a, b in permutations(range(4), 2):
            check(not copy(h, p, q, order, a, b))

    left, right = ones(h, p), ones(h, q)
    check((status(h, left), status(h, right)) == ("left", "right"))
    check(left ^ right == {2, 5})
    for triangle, b in [((2, 5, 9), left & right), ((2, 5, 1), left | right)]:
        check(h.subgraph(triangle).size() == 3)
        check(len({i in b for i in triangle}) == 1)
    interior = sorted(set(h) - set(Z))
    endings = [ones(h, read(word, d)) for word in FINISHES]
    for b in left, right:
        check(all(status(h, b ^ {i}) == "odd" for i in interior))
        wins = {pair for pair in combinations(interior, 2)
                if status(h, b ^ set(pair)) == "fill"}
        check(wins == {tuple(sorted(b ^ t)) for t in endings})
        print(status(h, b), "successful pairs", sorted(wins))
    print("No copy for 24 renamings and 12 centre pairs. Both complete colourings checked.")


if __name__ == "__main__":
    main()
