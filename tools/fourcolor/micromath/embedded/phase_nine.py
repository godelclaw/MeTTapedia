"""A sharp nine-vertex circuit at a pentagon and a protected turn elsewhere.

All evidence here is finite. The matching masks use the lexicographic
edge numbering from phase_barriers. The two examples share a sphere.
"""

import networkx as nx

from augment import check, edge, geometry, remainder, short_separators
from four_port import dual, inputs
from phase_barriers import options, single


ROWS = (
    (1, 2, 3, 4, 12), (2, 4, 5, 6), (6, 7, 12, 21), (4, 10, 12, 14), (5, 14),
    (6, 14, 15, 16), (7, 16), (8, 16, 17, 21, 24, 26), (9, 17, 18, 21),
    (11, 18, 20, 21), (11, 12, 13, 14, 21, 22), (20, 21, 22), (21,),
    (14, 22, 23, 27), (15, 27), (16, 26, 27), (26,), (18, 24, 25),
    (19, 20, 25), (20, 23, 25, 27), (22, 23), (), (23,), (27,),
    (25, 26, 27), (27,), (27,), ())
MASKS = (
    158250091634399739323914, 86408334596236858933556,
    85317203599295011625153, 7761553480736773925386,
    7761549522325397349898, 209152701782037018843425)


def odd_circuits(g, f):
    result = []
    for side in nx.connected_components(remainder(g, f)):
        if len(side) % 2:
            exits = sum((x in side) != (y in side) for x, y in f)
            result.append((len(side), exits))
    return sorted(result)


def main():
    g = dual(ROWS)
    d = geometry(g)
    check(len(g) == 52 and g.size() == 78)
    check(short_separators(g, d) == {(5, (5, 47)): 19})
    check(min(nx.shortest_path_length(remainder(g, [(i, j)]), i, j)
              for i, j in g.edges()) == 4)
    for x, y in d.edges():
        single(g, d, x, y)
    faces = {e["primal"]: sorted([len(d[x]), len(d[y])]) for x, y, e in d.edges(data=True)}
    f, h, m, n, win, third = (frozenset(s) for s in inputs(g, MASKS))
    check(all(nx.is_perfect_matching(g, q) for q in (f, h, m, n, win, third)))
    check(f & h == {(24, 29)} and faces[24, 29] == [5, 6])
    check(odd_circuits(g, f) == [(15, 9), (37, 9)])
    check(odd_circuits(g, h) == [(9, 7), (43, 7)])
    small = nx.node_connected_component(remainder(g, h), 29)
    check(len(small) == 9 and [e for e in h if set(e) <= small] == [(35, 49)])
    for name, start, count in (("F", f, 9), ("H", h, 7)):
        moves = [q for mark, choices in options(g, start) for q in choices]
        check(len(moves) == len(set(moves)) == count)
        for q in moves:
            profile = odd_circuits(g, q)
            check(len(profile) == 2)
            check(all(size >= 9 and exits >= 7 and (exits >= 13 or size > exits)
                      for size, exits in profile))
        print(name, "partners", count, "ready 0, all four circuit restrictions hold")

    # An alternative first mark leads to a five-edge boundary.
    check(f & m == {(22, 43)} and faces[22, 43] == [5, 5])
    check(m & n == {(5, 8)} and faces[5, 8] == [5, 6])
    check(odd_circuits(g, n) == [(5, 5), (47, 5)])
    rim = {edge(5, 7), edge(7, 15), edge(15, 18), edge(18, 8), edge(8, 5)}
    check(any({d[v][u]["primal"] for u in d[v]} == rim for v in d))
    check(nx.node_connected_component(remainder(g, n), 5) == {0, 1, 5, 6, 7})
    check((0, 1) in m and (6, 14) in n & win and (5, 7) in win)
    check(nx.is_simple_path(remainder(g, win), [18, 8, 5, 0, 1, 6, 7, 15]))
    check(m & win == {(15, 18)} and not win & third)
    print("two changes from F via marks 22-43 and 15-18, disjoint finish verified")


if __name__ == "__main__":
    main()
