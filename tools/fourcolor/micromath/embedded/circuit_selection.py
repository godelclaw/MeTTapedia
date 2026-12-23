"""Check the two intersection tests and the joint circuit criterion.

The small circuits are generated from the cubic graph before looking at
any partner. Compare the phase test with *every* partner at the mark.
The bound nine applies to this diagnostic only.
"""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations_with_replacement, product

import networkx as nx

from augment import check, edge, edges, geometry, remainder
from cycle_window import square
from site_orbit import dual, exchange, nonagon, UPPER
from twin_cut import example


def circuits(g, limit):
    """Emit each simple circuit once, at its least vertex."""
    for root in g:
        todo = [(root,)]
        while todo:
            path = todo.pop()
            for v in g[path[-1]]:
                if v == root and len(path) >= 3 and path[1] < path[-1]:
                    yield frozenset(path), edges(path + (root,))
                elif v > root and v not in path and len(path) < limit:
                    todo.append(path + (v,))


def compatible(component, x, y, f, h, ring):
    """Keep the request on every visit to the same component."""
    if edge(x, y) in ring:
        return False
    fixed = {component[x], component[y]}
    flip = {component[u] for u, v in ring & h}
    if not fixed.isdisjoint(flip):
        return False
    return all(component[u] not in flip for u, v in ring - f - h)


def test(g):
    limit = 9
    loops = defaultdict(list)
    for vertices, ring in circuits(g, limit):
        for v in vertices:
            loops[v].append((vertices, ring))
    faces = geometry(g)
    boundaries = {a: {faces[a][b]['primal'] for b in faces[a]} for a in faces}
    full, partners, sites, terminal = exchange(g)
    finish = {i for i, marks in sites.items()
              if any(k in terminal for e in marks for k in partners[e][i])}
    parts = {}
    for i, marks in sites.items():
        if i not in terminal and marks:
            components = nx.connected_components(remainder(g, full[i]))
            parts[i] = {v: c for c in map(frozenset, components) for v in c}

    @lru_cache(maxsize=None)
    def sides(i, x, y):
        c = parts[i]
        check(y not in c[x])
        others = list(set(c.values()) - {c[x], c[y]})
        result = []
        for pick in product((False, True), repeat=len(others)):
            s = c[x].union(*(r for r, keep in zip(others, pick, strict=True) if keep))
            if nx.is_connected(g.subgraph(s)):
                result.append(s)
        return result

    def disjoint(i, j, x, y):
        return parts[i][x].isdisjoint(parts[j][y])

    count = hits = both = conflicts = alternating = 0
    shortest = {}
    for a, b, info in faces.edges(data=True):
        if 5 not in (faces.degree(a), faces.degree(b)):
            continue
        mark = info['primal']
        x, y = mark
        for i, j in partners[mark].edges:
            if i in terminal or j in terminal:
                continue
            count += 1
            crossed = not (disjoint(i, j, x, y) or disjoint(j, i, x, y))
            candidates = [r for f, r in boundaries.items() if f not in (a, b)
                          and len(r & full[i]) >= 2 and len(r & full[j]) >= 2]
            for u, v in (mark, mark[::-1]):
                every = all(any(square(r, s, t) for r in candidates)
                            for s, t in product(sides(i, u, v), sides(j, u, v)))
                check(every == crossed)
            if not crossed:
                hits += 1
                check(i in finish and j in finish)
            elif i in finish and j in finish:
                both += 1

        for i in partners[mark]:
            if i in terminal:
                continue
            options = set(partners[mark][i])
            h = full[min(options)]
            for u, v in (mark, mark[::-1]):
                score = []
                for vs, ring in loops[v]:
                    if not parts[i][u].isdisjoint(vs):
                        continue
                    ok = compatible(parts[i], u, v, full[i], h, ring)
                    check(ok == any(ring.isdisjoint(full[k]) for k in options))
                    pair_test = all(any(e not in full[k] and f not in full[k] for k in options)
                                    for e, f in combinations_with_replacement(ring, 2))
                    check(ok == pair_test)
                    if ok:
                        score.append(len(vs))
                    elif all(any(e not in full[k] for k in options) for e in ring):
                        conflicts += 1
                        # All but v are matched internally by F. Thus no
                        # vertex other than v can have two gap requests.
                        if len(ring & full[i]) * 2 == len(vs) - 1:
                            alternating += 1
                actual = [len(parts[k][v]) for k in options - terminal
                          if disjoint(i, k, u, v) and len(parts[k][v]) <= limit]
                check(sorted(set(actual)) == sorted(set(score)))
                if score:
                    check(i in finish)
                    shortest[i] = min(shortest.get(i, limit + 1), min(score))

    # From a retained matching with no finish, keep an actual new partner.
    # Measure the shortest isolating circuit accessible at *any* of its marks.
    after = Counter()
    for i in parts.keys() - finish:
        reachable = {k for e in sites[i] for k in partners[e][i]}
        after[min((shortest[k] for k in reachable if k in shortest), default=None)] += 1
    return count, hits, both, conflicts, alternating, dict(after)


if __name__ == '__main__':
    for name, g, expected in [
        ('upper', dual(UPPER), (2175, 1441, 734, 686, 98, {5: 4, 9: 2})),
        ('nonagon', nonagon(), (1935, 1204, 731, 654, 54, {})),
        ('twin', example(), (1931, 1038, 878, 522, 55, {5: 3})),
    ]:
        counts = test(g)
        check(counts == expected)
        print(name, *counts)
