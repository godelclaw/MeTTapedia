"""An inclusion-minimal path of gaps on a truncated sphere.

Read real edge values on a cubic graph. Switch full complementary
cycles and also colour the graph independently via the face centres.
The calculation of distance holds with the matching values fixed.
"""

from collections import defaultdict
from itertools import pairwise

import networkx as nx

from augment import check, edge, geometry, remainder, short_separators


def sphere(n):
    """Truncate a sphere with 2n six-rings and two six-valent poles."""
    check(n >= 1)
    size = 2*n
    north, south = 6*size, 6*size+1

    def v(i, j):
        return 6*i + j % 6

    faces = {}

    def add(a, b, c, k):
        tri = frozenset((a, b, c))
        check(len(tri) == 3 and tri not in faces)
        faces[tri] = k

    for j in range(6):
        add(north, v(0, j), v(0, j+1), 1+j%2)
        add(south, v(size-1, j), v(size-1, j+1), 2+j%2)
        for i in range(size-1):
            add(v(i, j), v(i, j+1), v(i+1, j), 3)
            add(v(i, j+1), v(i+1, j), v(i+1, j+1), 1)

    g = nx.Graph()
    full = {}
    sides = defaultdict(list)
    for tri, k in faces.items():
        for i in tri:
            j, l = tri - {i}
            a, b = (i, j), (i, l)
            g.add_edge(a, b)
            full[edge(a, b)] = k
            sides[edge(j, l)].append(k)
    matching = set()
    for (i, j), (x, y) in sides.items():
        check(x != y)
        a, b = (i, j), (j, i)
        g.add_edge(a, b)
        matching.add(edge(a, b))
        full[edge(a, b)] = x ^ y
    check(nx.is_perfect_matching(g, matching) and len(g) == 72*n)
    local = remainder(g, matching)
    for i, j in g:
        check(len(local[i, j]) == 2)
        check({full[edge((i, j), b)] for b in g[i, j]} == {1, 2, 3})
    for i in range(south+1):
        check(nx.is_connected(local.subgraph([a for a in local if a[0] == i])))
    gaps = nx.Graph()
    for j in (0, 3):
        gaps.add_edges_from(pairwise(v(i, j) for i in range(size)))
    for i in (0, size-1):
        for j in (1, 4):
            gaps.add_edge(v(i, j), v(i, j+1))
    check(nx.is_forest(gaps) and gaps.size() == 4*n+2)
    return g, matching, local, gaps, full


def paint(g, matching, local, gaps):
    """On a complementary ring, repeat at a gap and alternate elsewhere."""
    field = {e: int(not gaps.has_edge(*e[0])) for e in matching}
    for comp in nx.connected_components(local):
        ring = list(nx.find_cycle(local.subgraph(comp)))
        check(len(comp) == len(ring))
        value = 2
        for a, b in ring:
            field[edge(a, b)] = value
            value ^= int(not gaps.has_edge(*b))
        check(value == 2)
    check({edge(*e[0]) for e in matching if field[e] == 0} ==
          {edge(*e) for e in gaps.edges})
    verify(g, field, matching)
    return field


def verify(g, field, matching):
    for a in g:
        x, y, z = (field[edge(a, b)] for b in g[a])
        check(x ^ y ^ z == 0)
    for a, b in g.edges:
        e = edge(a, b)
        check((field[e] in (0, 1)) == (e in matching))


def compare(local, field, i, j):
    def colour(a):
        u, v = (field[edge(a, b)] for b in local[a])
        check(u == v and u in (2, 3))
        return u
    return colour((i, j)) ^ colour((j, i))


def transport(g, matching, local, gaps, field, target):
    """Each tree has two possible orientations. Take the smaller support."""
    switches = set()
    for comp in nx.connected_components(gaps):
        root = min(comp)
        flip = {root: 0}
        for i, j in nx.bfs_edges(gaps, root):
            flip[j] = flip[i] ^ compare(local, field, i, j) ^ target[edge(i, j)]
        part = {i for i in comp if flip[i]}
        switches.update(min((part, comp-part), key=len))
    result = field.copy()
    for i in sorted(switches):
        for u, v in local.edges:
            if u[0] == i:
                check(u[0] == v[0])
                result[edge(u, v)] ^= 1
        verify(g, result, matching)
    check(all(result[e] == field[e] for e in matching))
    check(all(compare(local, result, i, j) == target[edge(i, j)] for i, j in gaps.edges))
    return len(switches), result


def example(n):
    g, m, local, gaps, full = sphere(n)
    # Check the physical geometry independently of the face labelling.
    if n <= 3:
        dual = geometry(g)
        check(set(short_separators(g, dual)) == {(5, (5, len(g)-5))})
    old = paint(g, m, local, gaps)
    same = {edge(i, j): 0 for i, j in gaps.edges}
    _, start = transport(g, m, local, gaps, old, same)
    request = same.copy()
    request[edge(6*(n-1), 6*n)] = 1
    distance, _ = transport(g, m, local, gaps, start, request)
    check(distance == n)
    varied = {e: i % 2 for i, e in enumerate(sorted(same))}
    transport(g, m, local, gaps, start, varied)
    # Keep one cycle fixed but change half of a neighbour.
    broken = start.copy()
    broken[next(iter(set(start)-m))] ^= 1
    check(any(sum(broken[edge(u, v)] for v in g[u]) % 2 for u in g))
    check(all(full[e] != 0 for e in start))
    print("n", n, "vertices", len(g), "gaps", gaps.size(), "distance", distance)


if __name__ == "__main__":
    for length in (1, 2, 3, 10):
        example(length)
