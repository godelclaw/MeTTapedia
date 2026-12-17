"""Reconstruct strict paths and check the whole matching and sign field at each step."""

from collections import Counter
from functools import cache
from itertools import combinations

import networkx as nx

from augment import check, edge, geometry, remainder, short_separators, state
from local_reach import all_matchings, members, signs


def sites(edges):
    return {i for e in edges for i in e}


def mandatory(g, p):
    return {edge(x, y) for x, y in g.edges if p[x] == p[y]}


def compatible(m, edges):
    full = sites(m)
    return {e for e in edges if full.isdisjoint(e)}


def step(g, m, p, n):
    """The target n is terminal. Only m and the returned state count as legal moves."""
    j = mandatory(g, p)
    b = m-n
    limit = len(b)
    if len(m) + limit < len(n):
        kind = 'fill'
    elif b-j:
        kind = 'discard'
        limit -= 1
    else:
        tips = sites(b)
        missing = sites(n-m)
        parts = [s for s in nx.connected_components(remainder(g, m | n))
                 if not tips.isdisjoint(s)]
        check(len(parts) == len(b) and all(len(s & tips) == 2 for s in parts))
        path = min(parts, key=lambda s: (len(s & missing), min(s)))
        check(len(missing) == 4*len(b) and len(path & missing) <= 4)
        limit -= 2
        p = {x: p[x] ^ (x in path) for x in g}
        j = mandatory(g, p)
        check(len(j-n) == limit and len(j-m) <= 4)
        kind = 'turn'
        while not nx.is_matching(g, j):
            h = Counter(v for e in j for v in e)
            hot = min(i for i in h if h[i] >= 2)
            p[hot] ^= 1
            r = mandatory(g, p)
            check(len(r) < len(j) and len(r-n) <= len(j-n) and len(r-m) <= len(j-m))
            kind = 'cool'
            j = r
    check(len(j-n) <= limit and len(j-m)+2*limit <= 2*len(b))
    keep = j | compatible(j, m)
    check(len(m-keep) <= 8)
    discard = max(0, len(keep-n)-limit)
    check(discard <= min(6, len(keep-n-j)))
    keep -= set(sorted(keep-n-j)[:discard])
    check(len(keep)+len(keep-n) <= len(n) and len(keep) <= len(m)+2)
    if len(keep) <= len(m):
        keep |= set(sorted(compatible(keep, n))[:len(m)+1-len(keep)])
    check(len(m) < len(keep) <= len(m)+2 and len(m-keep) <= 14 and len(m ^ keep) <= 30)
    return keep, p, kind


def run(g, m, p, n, inspect=lambda m, p: None):
    state(g, n)
    check(len(n)*2 == len(g))
    trace = []
    while True:
        check(nx.is_matching(g, m) and mandatory(g, p) <= m)
        check(len(m)+len(m-n) <= len(n))
        inspect(m, p)
        if m == n:
            return trace
        prev = m
        m, p, kind = step(g, m, p, n)
        trace.append((kind, len(prev ^ m)))


def dodecahedron():
    """Compare every eligible state-target pair with the uncompressed state graph."""
    g = nx.dodecahedral_graph()
    edges = sorted(edge(*e) for e in g.edges)
    vertices = {(m, p) for m in all_matchings(g, edges) for p in signs(g, edges, m)}
    check(len(vertices) == 2155)
    masks = {m: {edges[i] for i in members(m)} for m, _ in vertices}
    terminal = [m for m in masks.values() if len(m) == 10]

    def inspect(m, p):
        mask = sum(1 << edges.index(e) for e in m)
        label = sum((p[i] ^ p[0]) << i for i in g)
        check((mask, label) in vertices)

    stats = Counter()
    jobs = 0
    for f, bits in sorted(vertices):
        m = masks[f]
        p = {i: (bits >> i) & 1 for i in g}
        candidates = [n for n in terminal if len(m)+len(m-n) <= 10]
        if len(m) == 6:
            check(candidates)
        for n in candidates:
            stats.update(run(g, m, p, n, inspect))
            jobs += 1
    check(all(any(k == branch for k, price in stats)
              for branch in ('turn', 'cool', 'fill', 'discard')))
    print('dodecahedron', jobs, 'state-target pairs', sorted(stats.items()))


def spines(m, d):
    """Two triangulated discs glued along a common cycle. Dualise by triangle incidence."""
    k = 2*m+3
    faces, incidence = [], {}

    def add(*vs):
        for x, y in combinations(vs, 2):
            incidence.setdefault(edge(x, y), []).append(len(faces))
        faces.append(vs)

    for s, base in [(0, k), (d, k+m)]:
        def r(i):
            return (s+i) % k
        for j in range(m):
            h = base+j
            add(h, r(j+2), r(j+3))
            add(h, r(-j), r(1-j))
            if not j:
                add(h, r(1), r(2))
            if j == m-1:
                for a in range(m+2, m+4):
                    add(h, r(a), r(a+1))
            else:
                add(h, h+1, r(-j))
                add(h, h+1, r(j+3))
    check(all(len(v) == 2 for v in incidence.values()))
    t, g = nx.Graph(list(incidence)), nx.Graph(list(incidence.values()))
    check(len(faces) == len(g) == 4*k-10 and len(t) == k+2*m)
    check(Counter(dict(t.degree()).values()) == {5: 12, 6: len(t)-12})
    check(set(short_separators(g, geometry(g))) == {(5, (5, len(g)-5))})
    return g, t, {e: edge(*row) for e, row in incidence.items()}


def paint(m, d):
    check(m % 2 == 0 and 3 <= d <= m-2)
    k = 2*m+3
    a = m-d if d % 2 else -1
    out = {}
    for i in range(k):
        t = (a+i) % k
        out[i] = (2, 0, 1, 0)[t % 4] if t else 3
    for base, s in [(k, a), (k+m, a+d)]:
        for j in range(m):
            phase = j-m if s == m else j-s+1+(j > s)
            out[base+j] = (3, 1, 3, 2)[phase % 4]
    return out


def peak(t, dual):
    """Pair the odd faces at minimum total distance, then use shortest paths."""
    odd = tuple(sorted(x for x in t if t.degree[x] % 2))
    paths = {i: nx.single_source_shortest_path(t, i) for i in odd}

    @cache
    def best(s):
        if not s:
            return 0, []
        return min((v+len(path)-1, [path]+parts)
                   for j in range(1, len(s))
                   for path in [paths[s[0]][s[j]]]
                   for v, parts in [best(s[1:j]+s[j+1:])])

    price, paths = best(odd)
    out = {dual[edge(x, y)] for path in paths for x, y in zip(path, path[1:])}
    check(len(out) == price)
    return out


def paired(m, d):
    g, t, dual = spines(m, d)
    colour = paint(m, d)
    check(all(colour[i] != colour[j] for i, j in t.edges))
    k = 2*m+3
    for i in range(k):
        check(len({colour[(i+j) % k] for j in range(2*d+4)}) >= 3)
    targets = [{dual[i, j] for i, j in dual if colour[i] ^ colour[j] == c} for c in (1, 2, 3)]
    cut = peak(t, dual)
    p = state(g, cut)
    check(mandatory(g, p) == cut)
    target = max(targets, key=lambda n: len(n & cut))
    steps = run(g, cut, p, target)
    print('two spines', m, d, len(g), 'vertices, cut leaves', len(cut),
          'edges, steps', len(steps), 'largest edit', max(b for _, b in steps))


if __name__ == '__main__':
    dodecahedron()
    for dims in ((6, 3), (10, 4), (14, 11), (24, 7)):
        paired(*dims)
