"""A bracket exchange can require a new exterior matching.

This is a test of retaining the unused colour in the two inputs.
The example is colourable and admits other ways to finish.
"""

from collections import Counter
from itertools import combinations, product

import networkx as nx

from augment import check, edge, geometry, perfect, remainder, short_separators
from four_port import dual
from phase_barriers import single
from phase_hex_exchange import fresh
from phase_nine_choice import ready


ROWS = ((1, 2, 3, 4, 7), (2, 3, 5, 6), (4, 5, 8), (6, 7, 9, 10),
        (7, 8, 11, 12), (6, 8, 13), (9, 13, 14), (10, 11), (12, 13),
        (10, 14, 15), (11, 15), (12, 15, 16), (13, 16), (14, 16),
        (15, 16), (16,), ())
W = (16, 19, 18, 10, 6, 7)


def outside(g, matching):
    """Check all odd circuits away from the boundary."""
    return all(not c.isdisjoint(W) or len(c) % 2 == 0
               for c in nx.connected_components(remainder(g, matching)))


def clean(g, tips, pair):
    arms = {edge(w, tips[j]) for j, w in enumerate(W) if j not in pair}
    rest = set(g) - set(W) - {x for e in arms for x in e}
    for filling in perfect(g, rest):
        m = arms | filling
        check(nx.is_matching(g, m))
        check(set(g) - {x for e in m for x in e} == {W[t] for t in pair})
        if outside(g, m):
            yield m


def move(g, m, n, start):
    h = nx.Graph()
    h.add_edges_from(m ^ n)
    c = nx.node_connected_component(h, start)
    check(h.degree(start) == 1 and len(c) == h.subgraph(c).size() + 1)
    q = m ^ {e for e in m ^ n if e[0] in c}
    check(nx.is_matching(g, q))
    gaps = set(g) - {x for e in q for x in e}
    check(not gaps or any(gaps == {W[i-1], W[i]} for i in range(6)))
    return q, gaps


def trial(g):
    free = set(g) - set(W)
    tips = [next(x for x in g[w] if x in free) for w in W]
    check(len(set(tips)) == 6)
    exterior = list(perfect(g, free))
    check(len(exterior) == 14 and all(nx.is_perfect_matching(g.subgraph(free), b)
                                      for b in exterior))

    def mates(m):
        return [b for b in exterior if b.isdisjoint(m)]

    offers = {p: list(clean(g, tips, p)) for p in combinations(range(6), 2)}
    check(all(offers[i, j] for i, j in offers if j-i in (2, 3, 4)))
    results = Counter()
    for j in range(6):
        outer = edge(j, (j+2) % 6)
        for t in (3, 4, 5):
            i = (j+t) % 6
            middle = edge(i, (j+1) % 6)
            for m, n in product(offers[middle], offers[outer]):
                a, b = mates(m), mates(n)
                check(a and b and not mates(m | n))
                q, gaps = move(g, m, n, W[i])
                new = mates(q)
                check(bool(new) == outside(g, q))
                if not new:
                    results["mixed"] += 1
                    continue
                check(len(new) == 1 and len(gaps) == 2)
                winner = new[0]
                check(all(not winner <= left | right for left, right in product(a, b)))
                check(min(len(winner - old) for old in a+b) == 4)
                full = q | {edge(*gaps)}
                check(nx.is_perfect_matching(g, full) and ready(g, full))
                results["new pairing"] += 1
    check(results == {"mixed": 76, "new pairing": 20})
    print("All bracket exchanges", dict(results))


def replay():
    g = dual(ROWS)
    d = geometry(g)
    check(len(g) == 30 and Counter(dict(d.degree()).values()) == {5: 12, 6: 5})
    check(short_separators(g, d) == {(5, (5, 25)): 12})
    rim = {edge(W[i-1], W[i]) for i in range(6)}
    h, = [x for x in d if {d[x][y]["primal"] for y in d[x]} == rim]
    sides = {d[h][y]["primal"]: d.degree(y) for y in d[h]}
    check([sides[edge(W[i-1], W[i])] for i in range(6)] == [5, 6, 5, 5, 6, 5])
    for i, j, data in d.edges(data=True):
        single(g, d, i, j)
        check(next(fresh(g, data["primal"]), None) is not None)
    trial(g)


if __name__ == "__main__":
    replay()
