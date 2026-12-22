"""Which face actually supplies a successful change of partner?

Each input is a pair of unfinished perfect matchings meeting in one edge
on a pentagon. Both sets of candidate marks must be cuts. Check the
third-face condition and test two proposed ways to choose a new mark.
"""

from collections import Counter

import networkx as nx

from augment import check, geometry, remainder
from local_clock import UPPER
from site_orbit import dual, exchange, nonagon


def inspect(g):
    faces = geometry(g)
    full, partners, sites, terminal = exchange(g)
    cuts = {}
    for i, marks in sites.items():
        if not marks or i in terminal:
            continue
        sides = list(nx.connected_components(remainder(g, marks)))
        if len(sides) == 2:
            check(all((u in sides[0]) != (v in sides[0]) for u, v in marks))
            cuts[i] = sides[0]
    rim = {f: {faces[f][v]['primal'] for v in faces[f]} for f in faces}
    rows, examples = Counter(), {}
    for a, b, info in faces.edges(data=True):
        if 5 not in (faces.degree(a), faces.degree(b)):
            continue
        x, y = info['primal']
        for i, j in partners[x, y].edges:
            if i not in cuts or j not in cuts:
                continue
            check(full[i] & full[j] == {(x, y)})
            left, right = sites[i], sites[j]
            p, q = (cuts[t] if x in cuts[t] else set(g) - cuts[t] for t in (i, j))
            check(y not in p | q)
            low = {e for e in left if q.isdisjoint(e)}
            high = {e for e in right if p.issuperset(e)}
            back = {e for e in right if p.isdisjoint(e)}
            front = {e for e in left if q.issuperset(e)}
            check(low | front == left - {(x, y)} and high | back == right - {(x, y)})

            def odd(s):
                return {f for f, r in rim.items() if len(r & s) % 2}

            first, second = odd(low), odd(back)
            check(first == odd(high) and second == odd(front))
            check(all(len(s) % 2 == 0 for s in (first, second)))
            check(all(f not in first & second for f in (a, b) if faces.degree(f) <= 6))
            remote = {f for f, r in rim.items() if f not in (a, b)
                      and all(r & s for s in (low, high, back, front))}
            check(((first | second) - {a, b}) <= remote)
            if first and second:
                check(bool(remote))

            def succeeds(f):
                return any(k in terminal for t in (i, j) for e in rim[f] & sites[t]
                           for k in partners[e][t])

            near = succeeds(a) or succeeds(b)
            far = any(map(succeeds, remote))
            check(near or far)
            if not remote:
                rows['no return'] += 1
                continue
            kind = 'both' if near and far else 'incident only' if near else 'remote only'
            rows[kind] += 1
            if kind not in examples:
                examples[kind] = (x, y), i, j, sorted(remote)
    return rows, examples


if __name__ == '__main__':
    for name, graph, expected in [
        ('upper', dual(UPPER), (567, 331, 28, 5)),
        ('nonagon', nonagon(), (488, 229, 7, 13)),
    ]:
        counts, examples = inspect(graph)
        check(counts == dict(zip(('no return', 'both', 'remote only', 'incident only'),
                                 expected, strict=True)))
        print(name, dict(counts))
        for kind in ('incident only', 'remote only'):
            print(kind, *examples[kind])
