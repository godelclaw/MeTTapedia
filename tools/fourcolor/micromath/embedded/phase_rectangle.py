"""An exchange test on an internally six-connected cubic sphere.

An exposed pair is clean when the matching avoids the rim edges,
misses just the specified bases and leaves no remote odd circuit.
Compare mixing two disjoint entries of one rectangle with choosing
the second input by the neighbours of a middle position.
"""

from collections import Counter
from itertools import combinations, product

import networkx as nx

from augment import check, edge, geometry, perfect, remainder, short_separators
from four_port import dual
from phase_barriers import single
from phase_hex_exchange import fresh
from phase_nine_choice import ready


ROWS = ((1, 2, 3, 8, 9), (2, 3, 4, 6), (6, 7, 8, 13), (4, 9, 10),
        (5, 6, 10), (6, 10, 11, 12), (7, 12), (12, 13, 18), (9, 13, 14),
        (10, 14, 15, 16), (11, 16), (12, 16, 17), (17, 18), (14, 18, 19),
        (15, 19), (16, 17, 19), (17,), (18, 19), (19,), ())
RIM = (10, 22, 30, 31, 20, 9)


def holes(g, m):
    check(nx.is_matching(g, m))
    missing = set(g) - {v for e in m for v in e}
    check(missing <= set(RIM))
    return tuple(i for i, t in enumerate(RIM) if t in missing)


def remote(g, m):
    return [c for c in nx.connected_components(remainder(g, m))
            if len(c) % 2 and c.isdisjoint(RIM)]


def candidates(g):
    """Every covered base uses its spoke. Match all remaining vertices."""
    outside = set(g) - set(RIM)
    tips = [next(v for v in g[x] if v in outside) for x in RIM]
    check(len(set(tips)) == 6)
    result = {}
    for pair in [()] + list(combinations(range(6), 2)):
        arms = {edge(RIM[i], y) for i, y in enumerate(tips) if i not in pair}
        left = outside - {v for e in arms for v in e}
        values = []
        for m in perfect(g, left):
            p = m | arms
            check(holes(g, p) == pair)
            if not remote(g, p):
                values.append(p)
        result[pair] = values
    return result


def changes(m, n):
    delta = nx.Graph()
    delta.add_edges_from(m ^ n)
    check({x for x in RIM if x in delta} == {x for x in delta if len(delta[x]) == 1})
    check(all(len(delta[x]) <= 2 for x in delta))
    for c in nx.connected_components(delta):
        yield c, {e for e in m ^ n if e[0] in c}


def finish(g, m, n, new):
    vacant = holes(g, new)
    if vacant and (len(vacant) != 2 or (vacant[1]-vacant[0]) % 6 not in (1, 5)):
        return None
    blocked = remote(g, new)
    for c in blocked:
        # Each circuit uses an edge discarded from each of the two inputs.
        for old in (m, n):
            check(any(x in c and y in c for x, y in old - new))
    if blocked:
        return False
    full = new.copy()
    if vacant:
        full.add(edge(*(RIM[i] for i in vacant)))
    check(nx.is_perfect_matching(g, full) and ready(g, full))
    return True


def rectangles(g, offers):
    counts = Counter()
    for j in range(3):
        a, b, x, y = j, j+1, j+3, (j+4) % 6
        for u, v in ((x, y), (y, x)):
            first, second = offers[edge(a, u)], offers[edge(b, v)]
            check(first and second)
            for m, n in product(first, second):
                options = set()
                parts = list(changes(m, n))
                # Include any extra alternating cycles in either orientation.
                for keep in product((False, True), repeat=len(parts)):
                    new = m.copy()
                    for take, (_, part) in zip(keep, parts, strict=True):
                        if take:
                            new ^= part
                    options.add(finish(g, m, n, new))
                check(True not in options)
                counts["odd" if False in options else "no eligible gap"] += 1
    check(counts == {"no eligible gap": 74, "odd": 34})
    print("Within rectangles", dict(counts))


def forks(g, offers):
    counts = Counter()
    for j in range(6):
        outer = edge(j, (j+2) % 6)
        for i in range(6):
            if (i-j) % 6 in (0, 1, 2):
                continue
            middle = edge(i, (j+1) % 6)
            for m, n in product(offers[middle], offers[outer]):
                (change,) = [p for c, p in changes(m, n) if RIM[i] in c]
                result = finish(g, m, n, m ^ change)
                check(result is not None)
                counts[j, result] += 1
    won = [counts[j, True] for j in range(6)]
    lost = [counts[j, False] for j in range(6)]
    check(won == [35, 45, 12, 19, 20, 26] and lost == [28, 30, 56, 35, 32, 25])
    print("Path from fourth position", sum(won), "complete and", sum(lost), "mixed")


def replay():
    g = dual(ROWS)
    d = geometry(g)
    check(len(g) == 36 and Counter(dict(d.degree()).values()) == {5: 13, 6: 6, 7: 1})
    check(short_separators(g, d) == {(5, (5, 31)): 13})
    check(min(nx.shortest_path_length(remainder(g, [(i, j)]), i, j)
              for i, j in g.edges()) == 4)
    for i, j, data in d.edges(data=True):
        single(g, d, i, j)
        check(next(fresh(g, data["primal"]), None) is not None)
    emb = nx.check_planarity(g)[1]
    check(emb.traverse_face(RIM[0], RIM[1]) == list(RIM)
          or emb.traverse_face(RIM[-1], RIM[-2]) == list(reversed(RIM)))
    offers = candidates(g)
    check(not offers[()] and all(offers[p] for p in offers if p))
    rectangles(g, offers)
    forks(g, offers)


if __name__ == "__main__":
    replay()
