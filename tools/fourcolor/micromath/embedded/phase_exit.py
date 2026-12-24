"""A marked pentagon and hexagon requiring more than four cells.

For the specified pair, neither starting matching allows a two- or
four-cell repair on an inclusion-minimal side through the mark.
Check all minimal sides two ways and exhibit repairs by disjoint moves.
"""

from collections import Counter

from augment import check, edge, perfect, remainder
from four_port import Opening, chart, dual, inputs, nx
from phase_region import grid, minimal, paired, regions, restore, word

# Upper rows of the sphere triangulation. Number cubic vertices by
# increasing triples, and matching bits by increasing cubic edge pairs.
ROWS = (
    (1, 3, 7, 30, 31), (2, 3, 4, 6, 30), (5, 6, 11, 29, 30), (4, 7, 32),
    (6, 10, 17, 32), (6, 11, 12, 13, 14, 15, 16), (13, 17), (8, 9, 18, 31, 32),
    (18, 19, 29, 31), (10, 18, 20, 25, 32), (17, 20, 21, 22, 32),
    (12, 19, 23, 29), (14, 23, 24), (15, 17, 21), (16, 24, 26),
    (16, 21, 22, 27), (26, 27), (21,), (19, 23, 25), (23, 29),
    (22, 24, 25, 28), (22,), (27, 28), (24, 25), (25, 26, 28), (),
    (27, 28), (28,), (), (30, 31), (31,), (), (),
)
MARK = (21, 44)
MASKS = (2023820360358634677380599954, 2573661622975874691516138828)


def crosses(a, e):
    i, j = e
    return ((a >> i) ^ (a >> j)) & 1


def small(d, links, m, arc):
    """Enumerate both orientations from the triangle implications."""
    rules = []
    for i, j in sorted(links[e] for e in m):
        common = set(d[i]) & set(d[j])
        check(len(common) == 2)
        rules.append((1 << i, 1 << j, word(common)))
    answers = []

    def grow(inside, outside):
        if inside & outside or any(inside & v == v for v in answers):
            return
        branch = None
        for a, b, corners in rules:
            # When both ends agree, each opposite corner must agree too.
            if inside & a and inside & b and inside & corners != corners:
                grow(inside | corners, outside)
                return
            if inside & corners and not inside & (a | b):
                if a & outside or b & outside:
                    grow(inside | (b if a & outside else a), outside)
                    return
                branch = a, b
        if branch is None:
            answers[:] = [v for v in answers if v & inside != inside] + [inside]
            return
        a, b = branch
        grow(inside | a, outside)
        grow(inside | b, outside | a)

    i, j = arc
    grow(1 << i, 1 << j)
    grow(1 << j, 1 << i)
    return set(answers)


def replay():
    g = dual(ROWS)
    chart(g, MARK, [5, 6])
    d = nx.Graph((i, j) for i, row in enumerate(ROWS) for j in row)
    tri = sorted({tuple(sorted((i, j, k))) for i, j in d.edges for k in set(d[i]) & set(d[j])})
    check(len(tri) == len(g) == 62 and set(d) == set(range(33)))
    links = {edge(i, j): edge(*(set(tri[i]) & set(tri[j]))) for i, j in g.edges}
    check(set(links.values()) == {edge(i, j) for i, j in d.edges})
    arc = links[MARK]
    check(arc == (13, 15) and [len(d[i]) for i in arc] == [5, 6])
    check(sorted(len(d[j]) for j in d[13]) == [5, 5, 6, 6, 8])
    odd = {i for i in d if len(d[i]) % 2}
    mask = word(d)
    f, h = map(frozenset, inputs(g, MASKS))
    Opening(g, MARK).start(f, h)

    def cut(bits):
        return frozenset(e for e, a in links.items() if crosses(bits, a))

    def parts(m):
        return [word(s & odd) for s in regions(d, links, m) if s & odd]

    def play(m, left, goal):
        # The target guides the replies. The first challenge is the mark.
        # Subsequent challenges come from actual odd regions of the new state.
        trace = []
        used = 0
        while True:
            bad = sorted(word(s) for s in regions(d, links, m) if len(s & odd) % 2)
            if not bad:
                restore(g, m)
                return trace
            e = MARK if not trace else min(e for e in goal if crosses(bad[0], links[e]))
            check(crosses(left, links[e]))
            a = min((v for v in small(d, links, m, links[e]) if v & left == v),
                    key=lambda v: (v.bit_count(), v))
            check(a and not a & used)
            trace.append((e, a))
            left ^= a
            used |= a
            m ^= cut(a)
            check(nx.is_perfect_matching(g, m) and m ^ cut(left) == goal)
            if len(trace) > 1:
                check(e in m)

    tree = [(i, j) for i, j in nx.bfs_edges(d, arc[0])]

    def integrate(change):
        diff = {links[e] for e in change}
        bits = 0
        for i, j in tree:
            if ((bits >> i) & 1) ^ (edge(i, j) in diff):
                bits |= 1 << j
        check(cut(bits) == change)
        return bits

    outcomes = {}
    for matching in perfect(g, set(g)):
        if MARK in matching:
            continue
        n = frozenset(matching)
        bits = integrate(n ^ f)
        check(bits not in outcomes)
        ok = nx.is_bipartite(remainder(g, n))
        outcomes[bits] = (n, parts(n), ok)
    check(len(outcomes) == 7600)
    for m, expected, direct in ((f, {0: 3}, 655), (h, {0: 76, 6: 10, 8: 18, 10: 14, 12: 7}, 26)):
        loops = [s for s in nx.connected_components(remainder(g, m)) if len(s) % 2]
        check(len(loops) == 2 and all(len(s & set(MARK)) == 1 for s in loops))
        shift = integrate(f ^ m)
        old = parts(m)
        costs = {}
        wins = {}
        for bits, (n, table, ok) in outcomes.items():
            cells = grid(old, table)
            check(paired(cells) == ok)
            costs[bits ^ shift] = len(cells) if ok else 0
            if ok and len(cells) == 2:
                wins[bits ^ shift] = wins[bits ^ shift ^ mask] = n
        check(len(wins) == 2 * direct)
        # Compare minimal sides from the full set of perfect matchings
        # with those obtained directly from the two local implications.
        sides = list(minimal([(s, s) for s in costs], mask))
        check({v for v, _ in sides} == small(d, links, m, arc))
        count = Counter(costs[s] for v, s in sides)
        check(count == expected)
        best = min(wins, key=lambda a: (a.bit_count(), a))
        restore(g, wins[best])
        trace = play(m, best, wins[best])
        check(len(trace) == 2)
        print("minimal sides by surviving cells (0 means failure)", sorted(count.items()))
        print("unrestricted two-cell matchings", direct, "disjoint moves", trace)


if __name__ == "__main__":
    replay()
