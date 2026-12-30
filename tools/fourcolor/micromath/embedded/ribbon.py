"""Two exact uses of the three-colour triangle test on the 92-vertex sphere."""

from port_surface import sphere
from readback import require
from spin import parts, read_graph, switch

EXAMPLES = [
    ("00201313012302022023201013132300312130321210132030212030323211321301321201032030232030323201",
     4, (1, 2), 5, [(1, 2, 7), (1, 7, 15), (1, 15, 5)], [(1, 1, 1), (3, 3, 25)]),
    ("02131023201202311013132312310200320213031031322031302123202131320210302010302131321231321230",
     5, (1, 2), 4, [(1, 2, 7), (2, 7, 8), (7, 8, 18), (8, 18, 19), (8, 19, 20),
                    (19, 20, 35), (20, 35, 21), (35, 21, 36), (21, 36, 22), (21, 22, 10),
                    (22, 10, 23), (10, 23, 11), (10, 11, 3), (11, 3, 4)], [(3, 3, 3)]),
]


def replay(adj, edges, start, key, initial, target, link, moves):
    p = tuple(map(int, start))
    require(len(p) == 92 and set(p) == set(range(4)), "complete input field")
    require(all(p[i] != p[j] for i, j in edges), "proper exterior")
    require(len(set(p[1:6])) == 4 and p[1:6].count(p[key]) == 1, "unique colour")
    z = [*range(key, 6), *range(1, key)]
    require(any((initial, target) == ((z[i], z[j]), z[k])
                for i, j, k in [(1, 2, 4), (2, 3, 1), (2, 3, 4), (4, 3, 1)]), "endpoints")
    seen = set(initial)
    for a, b, t in link:
        require({a, b} <= seen and t not in seen and t != 0, "use of triangle")
        require(b in adj[a] and t in adj[a] & adj[b], "present triangle")
        require(p[key] not in (p[a], p[b], p[t]), "avoids the fixed colour")
        seen.add(t)
    require(target in seen, "forced endpoint")
    free = {(i, c) for i in z for c in range(4) if p[i] != c and
            all(p[j] != c for j in adj[i] if j != 0)}
    require(free == ({(1, 1)} if len(moves) == 2 else set()), "available single sites")
    if len(moves) == 2:
        for d in (1, 2, 3):
            for group, _ in parts(p, edges, d):
                require(len(set(switch(p, group, d)[1:6])) == 4, "one switch cannot finish")
    words = [start[1:6]]
    for d, vertex, size in moves:
        group, = (g for g, _ in parts(p, edges, d) if vertex in g)
        require(len(group) == size, "component")
        p = switch(p, group, d)
        words.append("".join(map(str, p[1:6])))
        require(all(p[i] != p[j] for i, j in edges), "proper exchange")
    c, = set(range(4)) - set(p[1:6])
    rebuilt = (c, *p[1:])
    require(all(rebuilt[i] != rebuilt[j] for i in range(92) for j in adj[i]), "complete")
    print(len(link), "triangles,", " -> ".join(words), "centre", c)


if __name__ == "__main__":
    graph = sorted(read_graph(0))
    adj = sphere(92, graph)
    require(adj[0] == set(range(1, 6)) and all(i % 5 + 1 in adj[i] for i in adj[0]), "rim")
    for example in EXAMPLES:
        replay(adj, [e for e in graph if 0 not in e], *example)
