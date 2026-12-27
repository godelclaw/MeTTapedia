"""Reconstruct colourings beyond the subcubic limit on actual cubic spheres."""

from itertools import combinations

import networkx as nx

from augment import check, edge
from phase_jump_cover import open_square, recognize, sphere


def opened(n, cuts):
    g = sphere(n)[0]
    for i, j in cuts:
        a, b = (i, j), (j, i)
        g.remove_edge(a, b)
        for x in (a, b):
            u, v = g[x]
            g.remove_node(x)
            g.add_edge(u, v)
    return g


def finish(r, high, names):
    # On these examples one choice creates slack and leaves the rest
    # connected. The general proof in Lean can use pieces at cut vertices.
    colours = dict(zip(high, names, strict=True))
    for u, v in r.subgraph(high).edges():
        check(colours[u] != colours[v])
    small = r.subgraph(set(r)-set(high))
    lists = {}
    seen = {}
    for v in small:
        seen[v] = {colours[i] for i in r[v] if i in colours}
        check(len(seen[v]) <= 1)
        lists[v] = {0, 1, 2} - seen[v]
        check(small.degree(v) <= len(lists[v]))
    for y in small:
        for x, z in combinations(small[y], 2):
            check(not (seen[x] & seen[y] & seen[z]))
    for y in small:
        for x in small[y]:
            if lists[x] <= lists[y]:
                continue
            left = small.subgraph(set(small) - {x})
            if not nx.is_connected(left):
                continue
            colours[x] = min(lists[x] - lists[y])
            # y loses a neighbour without losing a name. Save it for last.
            for v in reversed(list(nx.bfs_tree(left, y))):
                colours[v] = min(lists[v] - {colours[w] for w in r[v] if w in colours})
            check(all(colours[i] != colours[j] for i, j in r.edges()))
            return colours
    raise ValueError("the single-deletion construction did not apply")


def replay(g, names):
    d, hit = recognize(g)
    marks, r, matching = hit
    high = sorted(i for i in r if d.degree(i) >= 8)
    check(len(high) == len(names))
    for i, j in combinations(r, 2):
        neighbours = set(r[i]) & set(r[j])
        check(len(neighbours) <= (0 if r.has_edge(i, j) else 1))
    q = finish(r, high, names)
    q.update(dict.fromkeys(marks, 3))
    w = {p: q[i] ^ q[j] for i, j, p in d.edges(data="primal")}
    check(all({w[edge(i, j)] for j in g[i]} == {1, 2, 3} for i in g))
    check(all({p for p in w if w[p] == i} != matching for i in (1, 2, 3)))
    distances = [nx.shortest_path_length(r, i, j) for i, j in combinations(high, 2)]
    print(len(g), "vertices, lengths", [d.degree(i) for i in high],
          "pin distances", distances, "colours", names, "checked edges", len(w))
    return distances


if __name__ == "__main__":
    replay(open_square(), [0])
    check(replay(opened(3, [(6, 7), (12, 13)]), [0, 1]) == [1])
    check(replay(opened(3, [(6, 7), (13, 14)]), [0, 0]) == [3])
    check(min(replay(opened(5, [(6, 7), (24, 25), (42, 43)]), [0, 0, 0])) >= 4)
