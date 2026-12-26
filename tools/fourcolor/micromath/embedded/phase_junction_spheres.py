"""Read the junction hypotheses on split poles of two cubic spheres."""

from collections import Counter
from itertools import combinations

import networkx as nx

from augment import check
from phase_low_spheres import extend
from phase_side_centres import select, verify


def triple(h, n, pole, origin):
    """Split a pole into three large faces and mend the three seams."""
    base = set(range(n))
    sectors = pole, len(h), len(h)+1
    h.add_nodes_from(sectors)
    for i in list(h[pole]):
        u, = set(h[i]) & base
        v, = set().union(*(set(h[j]) & base for j in h[i] if j > n+1)) - {u}
        start = u if (u+1) % n == v else v
        face = sectors[min(2, ((start-origin) % n)//2)]
        if face != pole:
            h.remove_edge(pole, i)
            h.add_edge(face, i)
    nx.add_cycle(h, sectors)
    for k in range(3):
        i = (origin+2*k) % n
        u, v = sectors[k-1], sectors[k]
        a, = set(h[i]) & set(h[u])
        b, = set(h[i]) & set(h[v])
        h.remove_edge(a, b)
        w = len(h)
        h.add_edges_from((w, j) for j in (a, b, i, u, v))
    return sectors


def build(n, both):
    base = nx.cycle_graph(n)
    base.add_edges_from((i, j) for j in (n, n+1) for i in range(n))
    h = extend(base)
    poles = [triple(h, n, n, 0)]
    if both:
        poles.append(triple(h, n, n+1, 4))
    return h, poles


def guard(h, poles, low, tiles, reserved):
    junctions = {i for i, _, _ in poles}
    dark = {i for _, i, _ in poles}
    first = set(h) - low - junctions | reserved
    ones = reserved | dark
    check(nx.is_empty(h.subgraph(ones)) and nx.is_empty(h.subgraph(first - ones)))
    check(all(set(t) <= low or first.intersection(t)
              for t in nx.enumerate_all_cliques(h) if len(t) == 3))
    options = [{x for x in t if not set(h[x]) & ones} for t in tiles]
    while True:
        keep = [{x for x in t if all(any(not h.has_edge(x, y) for y in row)
                                     for j, row in enumerate(options) if i != j)}
                for i, t in enumerate(options)]
        if keep == options:
            break
        options = keep
    check(all(keep))
    check(nx.is_empty(h.subgraph(junctions)))
    rest = h.subgraph(set(h) - first)
    for i in sorted(junctions):
        free = set(rest[i])
        for j in rest[i]:
            tail = set(rest[j]) - {i}
            if len(tail) == 1:
                k, = tail
                if k not in junctions and set(rest[k]) == {j}:
                    free.remove(j)
        print("junction", i, "contacts", sorted(rest[i]), "unpruned", sorted(free))
        check(len(free) <= 1)
    return first, ones, keep


def counts(h, first):
    cells = [tuple(c) for c in nx.enumerate_all_cliques(h) if len(c) == 3]
    check(len(cells) == 2*len(h) - 4)
    primal = nx.empty_graph(len(cells))
    for i, j in h.edges:
        if i in first or j in first:
            x, y = [k for k, t in enumerate(cells) if i in t and j in t]
            primal.add_edge(x, y)
    return sorted(map(len, nx.connected_components(primal)))


def compose(h, low, tiles, poles, reserve):
    first, ones, keep = guard(h, poles, low, tiles, reserve)
    check(all((set(h[x]) & set(h[y])) - low for x, y in h.subgraph(low).edges))
    for tile in poles:
        check(all(x not in low for x in tile) and h.subgraph(tile).size() == 3)
    print("available", dict(Counter(map(len, keep))))
    picks = select(h, low, tiles, keep)
    first |= picks
    ones |= picks
    p = {i: int(i in ones) for i in first}
    check(all(p[i] != p[j] for i, j in h.subgraph(first).edges))
    remaining = set(h) - first
    junctions = {i for i, _, _ in poles}
    interior = h.subgraph(remaining - junctions)
    check(max(dict(interior.degree()).values()) <= 2)
    c = nx.bipartite.color(interior)
    arms = {}
    for component in nx.connected_components(interior):
        for i in component:
            for j in set(h[i]) & junctions:
                arms.setdefault(frozenset(component), []).append((j, i))
    for contacts in arms.values():
        if len(contacts) > 1:
            for j, i in contacts:
                check(j not in c)
                c[j] = c[i]
    for j in junctions:
        c.setdefault(j, 0)
    for component, contacts in arms.items():
        flip, = {int(c[i] == c[j]) for j, i in contacts}
        for i in component:
            c[i] ^= flip
    p.update({i: 2+bit for i, bit in c.items()})
    check(set(p) == set(h) and all(p[x] != p[y] for x, y in h.edges))
    for t in nx.enumerate_all_cliques(h):
        if len(t) == 3:
            check({p[x] ^ p[y] for x, y in combinations(t, 2)} == {1, 2, 3})
    sizes = [counts(h, side) for side in (first, remaining)]
    check(all(k % 2 == 0 for row in sizes for k in row))
    print("trace sizes", sizes, "colouring", "".join(str(p[i]) for i in sorted(h)))


if __name__ == "__main__":
    for n, both, reserved in [(6, False, {10, 11, 22, 23, 46}),
                              (8, True, {12, 13, 24, 25, 40, 45, 46, 51, 60, 65})]:
        graph, junction_poles = build(n, both)
        compose(graph, *verify(graph), junction_poles, reserved)
