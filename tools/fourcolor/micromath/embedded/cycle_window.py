"""Test third-face selection on pairs outside the two-cut argument.

Use all pairs on pentagons for which both matchings are unfinished
and at least one set of possible marks leaves the graph connected.
Compare the cycles through each end with all connected choices
of sides. Search for a terminal exchange independently at every mark.
"""

from functools import lru_cache
from itertools import product

import networkx as nx

from augment import check, geometry, remainder
from site_orbit import dual, exchange, nonagon, UPPER
from twin_cut import example


def square(rim, s, t):
    # Labels 0,1,3,2 in cyclic order. Each nonconstant transition
    # must traverse one side of the square.
    def label(v):
        return 2 * (v in s) + (v in t)

    seen = set()
    for u, v in rim:
        a, b = sorted((label(u), label(v)))
        if a != b:
            seen.add((a, b))
    return seen == {(0, 1), (0, 2), (1, 3), (2, 3)}


def test(g):
    faces = geometry(g)
    rim = {a: {faces[a][b]['primal'] for b in faces[a]} for a in faces}
    full, partners, sites, terminal = exchange(g)
    bypass, cycles, finish = set(), {}, set()
    for i, marks in sites.items():
        if not marks or i in terminal:
            continue
        if nx.is_connected(remainder(g, marks)):
            bypass.add(i)
        cycles[i] = list(nx.connected_components(remainder(g, full[i])))
        if any(k in terminal for e in marks for k in partners[e][i]):
            finish.add(i)

    @lru_cache(maxsize=None)
    def choices(i, x, y):
        start = next(c for c in cycles[i] if x in c)
        check(y not in start)
        other = [c for c in cycles[i] if x not in c and y not in c]
        result = [start]
        for bits in product((False, True), repeat=len(other)):
            if not any(bits):
                continue
            s = start.union(*(c for c, keep in zip(other, bits, strict=True) if keep))
            if nx.is_connected(g.subgraph(s)):
                result.append(s)
        return result

    total = direct = expanded = 0
    for a, b, info in faces.edges(data=True):
        if 5 not in (faces.degree(a), faces.degree(b)):
            continue
        x, y = info['primal']
        for i, j in partners[x, y].edges:
            if i in terminal or j in terminal or (i not in bypass and j not in bypass):
                continue
            total += 1
            candidates = [r for f, r in rim.items() if f not in (a, b)
                          and len(r & full[i]) >= 2 and len(r & full[j]) >= 2]
            check(bool(candidates))
            systems = [(choices(i, u, v), choices(j, u, v)) for u, v in ((x, y), (y, x))]
            if any(not any(square(r, s[0], t[0]) for r in candidates) for s, t in systems):
                direct += 1
            elif any(not any(square(r, s, t) for r in candidates)
                     for left, right in systems for s, t in product(left, right)):
                expanded += 1
            else:
                continue
            check(i in finish or j in finish)
    return total, direct, expanded


if __name__ == '__main__':
    for name, g, expected in [
        ('upper', dual(UPPER), (1244, 605, 269)),
        ('nonagon', nonagon(), (1198, 494, 222)),
        ('twin', example(), (1147, 405, 214)),
    ]:
        counts = test(g)
        check(counts == expected)
        print(name, *counts)
