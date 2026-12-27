"""Separation by odd corners, measured without any initial face colours."""

from itertools import combinations

import networkx as nx

from augment import check, edge
from phase_end_piece import finish
from phase_jump_cover import recognize, sphere


def cubic(d):
    ok, rot = nx.check_planarity(d)
    check(ok)

    def face(i, j):
        triple = rot.traverse_face(i, j)
        check(len(triple) == 3)
        return tuple(sorted(triple))

    return nx.Graph((face(i, j), face(j, i)) for i, j in d.edges())


def flipped(n, sites):
    d, (a, old, _) = recognize(sphere(n)[0])
    rings = {}
    for x in a:
        i, = {v[0] for _, _, p in d.edges(x, data="primal") for v in p}
        rings[i] = x
    triples = {x: {i for i in rings if rings[i] in d[x]} for x in old}
    for i, j, k in sites:
        r = rings[i]
        t, = [v for v in triples if triples[v] == {i, j, k}]
        u, v = set(d[r]) & set(d[t])
        check(not d.has_edge(u, v))
        d.remove_edge(r, t)
        d.add_edge(u, v)
    return cubic(d)


def refined():
    # Subdivide each icosahedral triangle into four.
    base = nx.icosahedral_graph()
    d = nx.Graph()
    mid = {edge(i, j): 12+k for k, (i, j) in enumerate(base.edges())}
    for (i, j), x in mid.items():
        d.add_edges_from([(i, x), (x, j)])
        for k in set(base[i]) & set(base[j]):
            d.add_edges_from([(x, mid[edge(i, k)]), (x, mid[edge(j, k)])])
    return cubic(d)


def triangles(d):
    return {tuple(sorted((i, j, k))) for i, j in d.edges() for k in set(d[i]) & set(d[j])}


def inspect(g, repeated=False):
    d, exact = recognize(g)
    check(exact is None)  # the unrestricted jump graph is connected
    odd = {x for x in d if d.degree(x) % 2}
    ts = triangles(d)
    check(len(ts) == len(g))
    triples = [t for t in ts if odd.issuperset(t)]
    seeds = odd - set().union(*triples)
    jumps = nx.Graph()
    jumps.add_nodes_from(d)
    for i, j in d.edges():
        x, y = set(d[i]) & set(d[j])
        if not ({i, j} <= odd and (x in odd or y in odd)):
            jumps.add_edge(x, y)
    a = set().union(*(c for c in nx.connected_components(jumps) if seeds & c))
    if repeated:
        # Without all-odd corners, the forced set is the whole
        # connected jump graph. Test a separate independent set.
        check(not triples and a == set(d) and d.subgraph(a).size())
        a = odd
    check(not d.subgraph(a).size())
    r = d.subgraph(set(d)-a)
    corners = triangles(r)
    high = set().union(*corners) | {i for i in r if d.degree(i) >= 8}
    counts = {i: sum(i in t for t in corners) for i in r}
    check(all(2*r.degree(i) == d.degree(i) + counts[i] for i in r))
    print(len(g), "vertices, odd triples", len(triples), "seeds", len(seeds),
          "marks", len(a), "uncovered", len(corners), "max per face", max(counts.values()))
    return d, r, a, high, counts


def replay(g, parts):
    d, r, a, high, counts = inspect(g)
    check(max(counts.values()) == 1 and len(high) == 3*parts)
    inside = r.subgraph(high)
    check(max(dict(inside.degree()).values()) <= 3)
    check(max(map(len, nx.find_cliques(inside))) < 4)
    low = r.subgraph(set(r)-high)
    seen = {i: set(r[i]) & high for i in low}
    check(all(len(p) <= 1 for p in seen.values()))
    check(all(r.degree(i) <= 3 for i in low))
    for j in low:
        for i, k in combinations(low[j], 2):
            if seen[i] and seen[j] and seen[k]:
                contacts = seen[i] | seen[j] | seen[k]
                check(len(contacts) < 3 or inside.subgraph(contacts).size() > 0)
    # Choose the names on each triangle independently.
    order = sorted(high)
    q = {}
    for number, tri in enumerate(sorted(triangles(inside))):
        for j, v in enumerate(tri):
            q[v] = (number+j) % 3
    c = finish(r, order, [q[v] for v in order])
    check(all(c[i] == q[i] for i in order))
    c.update(dict.fromkeys(a, 3))
    w = {p: c[i] ^ c[j] for i, j, p in d.edges(data="primal")}
    check(all({w[edge(i, j)] for j in g[i]} == {1, 2, 3} for i in g))
    print(parts, "pinned triangles,", len(w), "checked edges")


if __name__ == "__main__":
    replay(flipped(2, [(6, 7, 12)]), 1)
    replay(flipped(3, [(6, 7, 12), (24, 25, 30)]), 2)
    replay(flipped(4, [(6, 7, 12), (24, 25, 30), (36, 37, 42)]), 3)
    _, r, _, high, counts = inspect(refined(), repeated=True)
    check(set(r) == high and set(counts.values()) == {2})
    check(set(dict(r.degree()).values()) == {4})
