"""A marked cubic sphere with minimum matching-change distance three.

The upper rows specify a triangulation. Edges of its cubic dual are
numbered in lexicographic order, starting at zero. Each step retains
exactly one common edge. The starting edge borders two octagons.
"""

import networkx as nx

from augment import check, edge, geometry, perfect, remainder, short_separators
from four_port import dual, inputs


ROWS = (
    (1, 3, 7, 30, 31), (2, 3, 4, 30), (4, 5, 6, 11, 29, 30), (4, 7, 10, 32),
    (6, 10), (6, 11, 12, 13, 14, 16, 26), (10, 13, 17), (8, 18, 31, 32),
    (11, 18, 19, 29, 31), (10, 18, 20, 23, 24, 25, 28, 32), (17, 20, 21, 32),
    (12, 19, 29), (14, 19, 23, 24), (15, 16, 17), (24, 25, 26), (16, 17, 21, 22, 27),
    (26, 27), (21,), (19, 23, 32), (23,), (21, 22, 28), (22,), (27, 28), (24,),
    (25,), (26, 28), (27, 28), (28,), (), (30, 31), (31,), (), ())
ROUTE = (
    486387339971685822283057298, 6273735323691608791730669089,
    2524467816173370031410579602, 1105317122788797247876378956)
DISJOINT = 2558697301063178223009220129
MARK = (32, 33)


def single(g, d, x, y):
    """Produce and check a flow with precisely one zero edge."""
    colour = {x: 0, y: 0}

    def extend():
        if len(colour) == len(d):
            return True
        options = [(set(range(4)) - {colour[v] for v in d[u] if v in colour}, u)
                   for u in d if u not in colour]
        choices, u = min(options, key=lambda a: (len(a[0]), -len(d[a[1]]), a[1]))
        for c in sorted(choices):
            colour[u] = c
            if extend():
                return True
            del colour[u]
        return False

    check(extend())
    flow = {e["primal"]: colour[u] ^ colour[v] for u, v, e in d.edges(data=True)}
    check({a for a, ink in flow.items() if not ink} == {d[x][y]["primal"]})
    for i in g:
        a, b, c = (flow[edge(i, j)] for j in g[i])
        check(a ^ b ^ c == 0)


def options(g, f):
    """Enumerate every possible mark and independently count its partners."""
    check(nx.is_perfect_matching(g, f))
    c = remainder(g, f)
    for mark in sorted(f):
        left = set(g) - set(mark)
        choices = {frozenset(p | {mark}) for p in perfect(c, left)}
        # The remaining degree-at-most-two components are paths and cycles.
        # Odd order forbids a matching. Each even cycle doubles the count.
        sub = c.subgraph(left)
        count = 1
        for part in nx.connected_components(sub):
            if len(part) % 2:
                count = 0
            elif sub.subgraph(part).size() == len(part):
                count *= 2
        check(len(choices) == count)
        for h in choices:
            check(f & h == {mark} and nx.is_perfect_matching(g, h))
        if choices:
            yield mark, choices


def main():
    g = dual(ROWS)
    d = geometry(g)
    check(len(g) == 62 and len(d) == 33 and g.size() == 93)
    check(short_separators(g, d) == {(5, (5, 57)): 19})
    check(min(nx.shortest_path_length(remainder(g, [(i, j)]), i, j)
              for i, j in g.edges()) == 4)
    for x, y in d.edges():
        single(g, d, x, y)
    ab, = [(x, y) for x, y, e in d.edges(data=True) if e["primal"] == MARK]
    check([len(d[v]) for v in ab] == [8, 8])
    route = [frozenset(f) for f in inputs(g, ROUTE)]
    end, = inputs(g, [DISJOINT])
    check(nx.is_perfect_matching(g, end) and not route[-1] & end)
    for a, b in zip(route, route[1:]):
        check(len(a & b) == 1 and nx.is_perfect_matching(g, b))
    frontier = {route[0]}
    seen = set()
    for depth, size in enumerate((1, 2, 14)):
        check(len(frontier) == size and route[depth] in frontier)
        seen.update(frontier)
        next_layer = set()
        for f in frontier:
            c = remainder(g, f)
            check(not nx.is_bipartite(c))
            check(next(perfect(c, set(g)), None) is None)
            if depth == 2:
                continue
            (mark, choices), = options(g, f)
            check(mark == MARK and len(choices) == (2 if depth == 0 else 8))
            pooled = remainder(g, frozenset.intersection(*choices))
            shore = nx.node_connected_component(pooled, mark[0])
            if depth == 0:
                cut = {edge(i, j) for i in shore for j in g[i] if j not in shore}
                check(len(shore) == 5 and mark[1] not in shore)
                check(cut == {MARK, (36, 39), (40, 41), (52, 56), (57, 58)})
                check(all(len(nx.node_connected_component(remainder(g, h), mark[0])) == 5
                          for h in choices))
            else:
                check(mark[1] in shore)
            next_layer.update(choices)
        print("distance", depth, "new matchings", size, "ready", 0)
        frontier = next_layer - seen
    print("verified 93 single-zero fields and minimum distance three")
    print("route marks", [next(iter(a & b)) for a, b in zip(route, route[1:])])


if __name__ == "__main__":
    main()
