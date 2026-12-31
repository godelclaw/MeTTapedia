"""An opening that forces three port colours on each of two circuits.

The negative check enumerates Tait colours up to a global permutation,
without assuming any bound on the number of intermediate exchanges.
"""

from collections import Counter
from itertools import permutations

from four_port import chart, dual, edge, nx
from sign_subsets import check


# Upper rows of a triangulation obtained by diagonal flips from phase_overlap.ROWS.
ROWS = (
    (1, 3, 6, 7, 8), (2, 3, 4, 5, 7), (5, 7, 13, 14), (4, 6, 9, 10),
    (5, 9, 11, 12), (11, 13), (8, 10, 16, 17, 18), (8, 14, 15), (15, 16),
    (10, 12, 20), (18, 19, 20), (12, 13, 21, 22), (20, 21), (14, 22),
    (15, 22, 23, 24), (16, 23), (17, 23, 25), (18, 25, 26, 27), (19, 27),
    (20, 21, 22, 27, 28), (21,), (22,), (24, 28), (24, 25), (25, 26, 28),
    (26,), (27, 28), (28,), ())
TIPS = (2, 3)
# Ternary labels in lexicographic order on unordered edges.
FIRST = "201100000210222010110212210201002210210210221220112110001012010122100122210211020"
SECOND = "102200000120111020220121120100221210110220121200210120122200111210012010021022210"


def stars(g, edges):
    check(set(g) == set(range(len(g))) and all(g.degree[v] == 3 for v in g), "cubic")
    return [tuple(sorted(edges.index(edge(v, w)) for w in g[v])) for v in range(len(g))]


def proper(g, edges):
    """Choose one representative by fixing all three edges at vertex zero."""
    rows = stars(g, edges)
    values = [-1] * len(edges)
    for c, e in enumerate(rows[0]):
        values[e] = c

    def visit(rest):
        todo = []
        for row in rest:
            fixed = [values[e] for e in row if values[e] >= 0]
            if len(set(fixed)) < len(fixed):
                return
            if len(fixed) < 3:
                todo.append(row)
        if not todo:
            yield tuple(values)
            return
        row = min(todo, key=lambda a: sum(values[e] < 0 for e in a))
        free = [e for e in row if values[e] < 0]
        for colors in permutations({0, 1, 2} - {values[e] for e in row}):
            for e, c in zip(free, colors, strict=True):
                values[e] = c
            yield from visit(todo)
            for e in free:
                values[e] = -1

    yield from visit(rows[1:])


def opening(g, edges, tips, digits):
    values = list(map(int, digits))
    check(len(edges) == len(values), "one colour per edge")
    for v, row in enumerate(stars(g, edges)):
        target = [0, 0, 0] if v in tips else [0, 1, 2]
        check(sorted(values[e] for e in row) == target, "opening")
    return dict(zip(edges, values, strict=True))


def ports(g, edges, word):
    row = stars(g, edges)
    field = opening(g, edges, TIPS, word)
    q = nx.Graph(e for e, ink in field.items() if ink)
    check(set(q) == set(g) - set(TIPS) and all(q.degree[v] == 2 for v in q), "circuits")
    return [tuple(next(i for i in row[v] if field[edges[i]] == 0) for v in circuit)
            for circuit in nx.connected_components(q)]


def replay():
    g = dual(ROWS)
    chart(g, TIPS, [5, 7])
    edges = sorted(edge(*e) for e in g.edges)
    a, b = [ports(g, edges, w) for w in (FIRST, SECOND)]
    check(list(map(len, a)) == [26, 26] and list(map(len, b)) == [52], "circuit lengths")
    hist = Counter()
    best = None
    for z in proper(g, edges):
        sizes = tuple(len({z[e] for e in ring}) for ring in a+b)
        hist[sizes] += 1
        if sizes[-1] <= 2 and best is None:
            best = z
    check(sum(hist.values()) == 748 and all(k[:2] == (3, 3) for k in hist), "forced palettes")
    check(best is not None, "two-colour control")
    print("Port palette sizes on the two openings", dict(sorted(hist.items())))
    print("Control colouring", "".join(map(str, best)))


if __name__ == "__main__":
    replay()
