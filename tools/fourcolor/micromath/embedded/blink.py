"""Replay a five-turn crossing and the hidden paths on the rotating family.

This checks particular fields. The termination proof for arbitrary
closed exteriors is in the LocalPortBlink modules.
"""

from readback import require
from spin import fields, read_graph, sphere, switch
from loom import component

RIMS = ((1, 2, 3, 4, 5), (0, 2, 7, 15, 5))
START = "33012032123031212102302121031300310130303203231032012121321020213130303203231020212120121023"


def links(adjacency, p, source, difference, omit=()):
    """Track a real component by its edge difference, retaining singletons."""
    graph = [set() for _ in p]
    for i, ns in enumerate(adjacency):
        if i not in omit:
            graph[i] = {j for j in ns if j not in omit and p[i] ^ p[j] == difference}
    return component(graph, source)


def faults(edges, p):
    return {e for e in edges if p[e[0]] == p[e[1]]}


def corners(adj, x):
    rim = RIMS[x]
    require(set(rim) == adj[x], "whole rim")
    result = []
    for i, j in zip(rim, rim[1:]+rim[:1]):
        require(i in adj[j], "rim edge")
        u, = adj[i] & adj[j] - {x}
        result.append(u)
    return result


def pins(adj, p):
    """Report each failed direction with the shared conflict colour fixed."""
    tips = set(corners(adj, 0)[1:4]) | set(corners(adj, 1)[1:4])
    pairs = {(i, j) for i in tips for j in adj[i] & tips if i < j}
    require(pairs == {(8, 9), (13, 14)}, "visible edges")
    for i, j in sorted(pairs):
        u, v = (i, j) if p[i] == p[0] else (j, i)
        require(p[u] == p[0] != p[v], "one marked end")
        for d in (1, 2, 3):
            if d != p[u] ^ p[v]:
                vertices = links(adj, p, u, d)
                if not {0, 1} <= vertices:
                    yield u, d, vertices


def travel(adj, edges, p, x):
    """Finish visibly or take one turn. Check the restriction to both holes."""
    rim = RIMS[x]
    require(len({p[i] for i in rim}) == 4, "saturated")
    j, = [j for j in range(5) if p[rim[j]] == p[rim[(j+2) % 5]]]
    r = rim[j:] + rim[:j]
    a, b, _, c, d = (p[i] for i in r)
    group = links(adj, p, r[0], a ^ c, (x,))
    stop = r[2] in group
    if stop:
        diff = b ^ d
        group = links(adj, p, r[1], diff, (x,))
        require(r[4] not in group, "separated")
    else:
        diff = a ^ c
        require(set(rim) & group == {r[0]}, "exactly one rim site")
    q = switch(p, group, diff)
    remain = set(group)
    field = p
    while remain:
        part = links(adj, field, min(remain), diff, (0, 1))
        require(part <= remain, "whole exterior component")
        field = switch(field, part, diff)
        remain -= part
    require(field == q, "same complete field")
    require(all(x in edge for edge in faults(edges, q)), "proper outside active end")
    if stop:
        require(b not in {q[i] for i in rim}, "a colour is free")
        q = tuple(b if i == x else k for i, k in enumerate(q))
        require(not faults(edges, q), "restored sphere")
    return q, stop


def cross():
    edges = read_graph(0)
    p = tuple(map(int, START))
    adj = sphere(92, sorted(edges))
    require(len(p) == 92 and faults(edges, p) == {(0, 1)}, "initial defect")
    require(p[0] not in (p[8], p[9]), "no mark")
    outer = corners(adj, 0)
    old = p
    for _ in range(5):
        p, done = travel(adj, edges, p, 0)
        require(not done, "complete first circuit")
    names = {p[i]: old[i] for i in RIMS[0]}
    require(set(names) == set(names.values()) == set(range(4)), "common permutation")
    p = (old[0],) + tuple(names[t] for t in p[1:])
    require(all(old[i] == p[i] for i in RIMS[0]), "restored rim")
    require(all(old[i] != p[i] for i in outer), "every tip changes")
    require(faults(edges, p) == {(0, 1)} and p[9] == p[0] != p[8], "first mark")
    for j in range(3):
        p, done = travel(adj, edges, p, 1)
        require(done == (j == 2), "second end")
    print("One full circuit, two turns at the other end, final switch and restoration")


def control(n):
    edges = read_graph(n)
    adj = sphere(92+30*n, sorted(edges))
    lost = {}
    for t, q in enumerate(fields(n)):
        p = (q[1],) + q[1:]
        if faults(edges, p) != {(0, 1)}:
            continue
        lost[t] = list(pins(adj, p))
    require(set(lost) == {2, 3, 4, 7, 8, 9, 12, 13, 14, 17, 18, 19}, "fault positions")
    require({t for t, h in lost.items() if h} == {2, 3, 4, 12, 13, 14}, "failed paths")
    q = fields(n)[2]
    p = (q[1],) + q[1:]
    require((9, 2, {9}) in lost[2], "missed component")
    p = switch(p, {9}, 2)
    require(faults(edges, p) == {(0, 1)} and p[0] not in (p[8], p[9]), "no mark")
    print(len(adj), "vertices, six positions pass the path test and six fail")


if __name__ == "__main__":
    cross()
    for length in (0, 1, 4):
        control(length)
