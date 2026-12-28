"""Implement simultaneous edge requests on one binary layer of a colouring.

The region test uses only the actual edges. On success we return a single
proper colouring and check every prescribed value. Run with assertions.
"""

from batch_distance import bit, parts
from bond_repair import ROWS, sphere
from triangle_contacts import fills, proper, reach, switch


def regions(g, p):
    assert proper(g, p)
    cl = {v: min(a) for a in parts(g, p, 3) for v in a}
    graph = {r: set() for r in cl.values()}
    for v in g:
        for w in g[v]:
            if cl[v] != cl[w]:
                graph[cl[v]].add(cl[w])
    assert reach(graph, min(graph), graph) == set(graph)
    return cl, graph


def assign(g, p, orders):
    cl, graph = regions(g, p)
    w = bit(1, p)
    tags = {}
    witness = {}
    for i, j, want in orders:
        assert j in g[i] and want in (0, 1)
        key = tuple(sorted((cl[i], cl[j])))
        b = w[i] ^ w[j] ^ want
        if key[0] == key[1]:
            if b:
                return None, [(i, j, want)]
            continue
        if key in tags and tags[key] != b:
            return None, [witness[key], (i, j, want)]
        tags[key] = b
        witness[key] = (i, j, want)

    # Integrate the interface changes. One unconstrained root per tree.
    assert sum(map(len, graph.values())) == 2*(len(graph)-1)
    queue = [min(graph)]
    change = {queue[0]: 0}
    for v in queue:
        for u in graph[v]:
            b = tags.get(tuple(sorted((u, v))), 0)
            if u not in change:
                change[u] = change[v] ^ b
                queue.append(u)
            assert change[v] ^ change[u] == b
    q = tuple(a ^ (3*change[cl[i]]) for i, a in enumerate(p))
    assert proper(g, q) and bit(3, p) == bit(3, q)
    out = bit(1, q)
    assert all(out[i] ^ out[j] == want for i, j, want in orders)
    return q, []


def changed_interface():
    full, g = sphere((), {5: 24, 6: 27, 7: 9, 9: 1})
    p = tuple(map(int, "0120121232030121323102301321230201030132030132313213132120"))
    r, _ = switch(g, p, 34, 2)
    word, left, right = "001010", 2, 4
    assert (left, right) in ROWS[word]
    side = set(g) - {2, 8, 9, 11, 19, 25, 26, 35, 38, 39, 47, 48, 49, 51}
    assert right in side and left not in side
    assert reach(g, right, side) == side
    assert reach(g, left, set(g)-side) == set(g)-side
    orders = [(i, j, int(word[i]) ^ int(word[j])) for i in range(6)
              for j in sorted(g[i]) if i < j < 6]
    assert assign(g, p, orders)[0] is not None
    orders += [(i, j, 1) for i in sorted(side) for j in sorted(g[i]-side)]
    _, fail = assign(g, p, orders)
    assert fail == [(7, 8, 1), (18, 19, 1)]
    old, tree = regions(g, p)
    new, later = regions(g, r)
    assert len(tree) == 4 and len(later) == 6
    assert old[7] == old[19] and old[8] == old[18]
    assert new[7] == new[19] and new[8] != new[18]
    assert all(p[i] == r[i] for i in (*range(6), 7, 8, 18, 19))
    print("Blocked requests", fail)
    q, fail = assign(g, r, orders)
    assert q and not fail
    t, _ = switch(g, q, left, q[left] ^ 1)
    patch = fills(t)[0]
    assert proper(full, t+patch) and t[:6] == (0, 1, 3, 0, 2, 1)
    print("Restored", t[:6], patch)


def annulus(n):
    # Two n-cycles, each quadrilateral split by a diagonal. The two
    # deleted caps are disconnected. The region graph is an n-cycle.
    assert n >= 4 and n % 2 == 0
    g = {v: set() for v in range(2*n)}
    for i in range(n):
        j = (i+1) % n
        for a, b in ((i, j), (i, i+n), (i+n, j+n), (i, j+n)):
            g[a].add(b)
            g[b].add(a)
    p = tuple((v % 2) ^ (3*(v//n)) for v in g)
    cl, graph = regions(g, p)
    assert all(cl[v] == v % n for v in g)
    assert all(graph[i] == {(i-1) % n, (i+1) % n} for i in graph)
    # Ask for exactly one change of phase around this cycle. Each pair
    # of regions has one request. Their sum contradicts telescoping.
    tags = {tuple(sorted((i, (i+1) % n))): int(i == 0) for i in range(n)}
    assert len(tags) == n and sum(tags.values()) % 2 == 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    changed_interface()
    annulus(6)
    annulus(60)
