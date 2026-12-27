"""Two local matching choices with the same nine-edge crossing mask."""

from collections import Counter

import networkx as nx

from augment import check, edge, geometry, perfect, remainder, short_separators, state, twenty_graph
from pair_complement import STARTS, ends


LIVE = (2, 4, 6, 8)
MOUTH = (0, 1, 3, 5, 6, 8, 10, 11, 13)
NORTH = {(2, 3), (4, 16), (6, 7), (9, 10), (12, 13), (14, 15), (17, 18)}
SOUTH = {(1, 2), (4, 5), (7, 8), (9, 17), (11, 12), (14, 15), (16, 18)}


def mirror(b):
    def flip(i):
        if i < 15:
            return (1-i) % 15
        return 15 + (-i) % 3 if i < 18 else 18
    return {edge(flip(i), flip(j)) for i, j in b}


def tubes(n, twist):
    check(n > 0 and twist in (0, 1, 2))
    g = nx.Graph()
    marks, m, base = set(), set(), set()
    for a in range(2):
        def w(i):
            return 19*a + i % 15

        for i in range(15):
            g.add_edge(w(i), w(i+1))
        for i in range(3):
            j = 5*i
            d = 19*a+15+i
            g.add_edges_from([(w(j-1), d), (w(j+2), d), (d, 19*a+18)])
            marks.add(edge(w(j), w(j+1)))
            m.update([edge(w(j+2), d), edge(w(j+3), w(j+4))])

    def wire(i, x, y):
        g.add_edge(x, y)
        if i not in LIVE:
            base.add(edge(x, y))

    left = MOUTH
    for k in range(n):
        def v(i):
            return 38+18*k+i % 18

        for i in range(9):
            wire(i, left[i], v(2*i))
            pair = edge(v(2*i), v(2*i+1))
            g.add_edges_from([pair, (v(2*i+1), v(2*i+2))])
            m.add(pair)
            if i in LIVE:
                base.add(pair)
        left = [v(2*i+1) for i in range(9)]
    for i in range(9):
        wire(i, left[i], 19+MOUTH[(twist-i) % 9])
    return g, m | marks, marks, base


def side(h, zone, ports):
    """Use actual local components. Exactly one must be odd."""
    pieces = list(nx.connected_components(h.subgraph(zone)))
    odd = [s for s in pieces if len(s) % 2]
    check(len(odd) == 1)
    return {i for i in LIVE if ports[i] in odd[0]}


def inspect(n, twist):
    g, m, marks, base = tubes(n, twist)
    d = geometry(g)
    check(Counter(dict(d.degree()).values()) == {5: 12, 6: 9*(n+1)})
    check(all(sum(d[i][j]["primal"] in marks for j in d[i]) + d.degree(i) == 6 for i in d))
    check(short_separators(g, d) == {(5, (5, len(g)-5)): 12})
    p = state(g, m)
    check({edge(i, j) for i, j in g.edges if p[i] == p[j]} == marks)
    check(set(g)-ends(m) == {18, 37})
    north = set(range(19))
    rest = set(g)-north
    gates = {edge(i, j) for i in north for j in g[i] if j in rest}
    check(len(gates) == 9 and all(p[i] == p[0] != p[j] for i, j in gates))
    check(all((i in north) == (p[i] == p[0]) for i in ends(marks)))
    check(sum(p[i] == p[0] for i in north) == 12)
    # Seven minus vertices have only six unpinned plus neighbours here.
    check(len({j for i in north if p[i] != p[0] for j in g[i]}-ends(marks)) == 6)

    def back(i):
        return LIVE[(LIVE.index(i) + n) % 4]

    patterns = [SOUTH] if twist == 0 else [mirror(SOUTH)] if twist == 2 else [NORTH, mirror(NORTH)]
    outcomes = []
    for south in patterns:
        t = {(19+i, 19+j) for i, j in south}
        root = side(remainder(g, t), set(range(19, 38)), [19+MOUTH[(twist-i) % 9] for i in range(9)])
        wanted = {back(i) for i in root}
        for cap in (NORTH, mirror(NORTH)):
            b = base | t | cap
            check(not (marks & b) and nx.is_perfect_matching(g, b))
            h = remainder(g, b)
            offered = side(h, north, MOUTH)
            check(offered == ({6, 8} if cap == NORTH else {2, 4}))
            check(wanted == side(h, rest, [38+2*i for i in range(9)]))
            ok = nx.is_bipartite(h)
            check(ok == bool(offered & wanted))
            outcomes.append(ok)
            if ok:
                # The selected gate is the only one of its colour.
                i = min(offered & wanted)
                use = edge(MOUTH[i], 38+2*i)
                allowed = remainder(h, gates-{use})
                k = {edge(x, y) for x, y in nx.max_weight_matching(allowed, maxcardinality=True)}
                check(k & gates == {use} and nx.is_perfect_matching(h, k))
                third = {edge(x, y) for x, y in g.edges}-b-k
                check(nx.is_perfect_matching(g, third))
                check([len(w & gates) for w in (k, third, b)] == [1, 3, 5])
    check(any(outcomes))
    if twist == 1 and n % 2 == 0:
        check(outcomes in ([True, False, False, True], [False, True, True, False]))
    print(len(g), "vertices, twist", twist, "compatible pairs", outcomes)


def obstruction():
    """The all-but-two rule fails even without prescribing the crossing mask."""
    g, _, _ = twenty_graph()
    geometry(g)
    for index, m in enumerate(STARTS):
        p = state(g, m)
        marks = {edge(i, j) for i, j in g.edges if p[i] == p[j]}
        check(len(marks) == 12 and len(g)-2*len(m) == 2)
        check(not list(perfect(g, set(g)-ends(marks))))
        x, y = sorted(set(g)-ends(m))
        a = p[x]
        check(a != p[y])
        r = {i for i in ends(marks) if p[i] != a} | {x}
        gates = {edge(i, j) for i in r for j in g[i] if j not in r}
        check(len(gates) == 21 and all(p[i] != a for i in r for j in g[i] if j not in r))
        spectrum = Counter()
        for b in perfect(g, set(g)):
            check(len(b & gates) + len(b & marks) == 11)
            if nx.is_bipartite(remainder(g, b)):
                spectrum[len(b & marks)] += 1
        check(max(spectrum) == 8 and min(spectrum) == 2*index and sum(spectrum.values()) == 108)
        print("12 marks, successful colour sizes on the marks", sorted(spectrum.items()))


if __name__ == "__main__":
    obstruction()
    for length, turn in ((1, 0), (2, 1), (7, 2), (12, 1)):
        inspect(length, turn)
