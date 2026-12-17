"""Six-wire tubes with separated parity obstructions on one residual strand."""

from itertools import pairwise
import networkx as nx

from augment import check, edge, edges, exchange, geometry, remainder, short_separators, state

# Entries in cyclic order on each 12-cycle. The index in B is the
# number of the wire that continues to the corresponding entry in A.
A = (0, 1, 4, 6, 8, 10)
B = (9, 11, 2, 3, 5, 7)
EVENS = tuple(range(0, 12, 2))
ODDS = tuple(range(1, 12, 2))
# Row signs, selected incoming wires, selected horizontal edges (i,i+1).
PERIOD = (
    ("+-++-+-+-+-+", (1, 2, 3, 4, 5), (2, 11)),
    ("+--+-+--+-+-", (0, 4, 5), (1, 3, 6)),
    ("+-+-+--+-++-", (0, 1, 4), (3, 5, 9)),
    ("-+-+-++-+-+-", (1, 2, 5), (5, 8, 11)),
    ("++-+-+-+--+-", (2, 3, 5), (0, 8)),
)
TIPS = (1, 2, 3, 4, 5)
FIRST = ("+-+-+-+-+-+-", TIPS, (0,))
LAST = ("+-+-+-+-+-+-", TIPS, (11,))


def tube(n):
    check(n > 0)
    g, m, wires, q = nx.Graph(), set(), set(), {}
    tip = list(range(6))
    for j in range(6):
        g.add_edge(j, (j+1) % 6)
        q[j] = j % 2
    for i, (word, ports, cross) in enumerate((FIRST,)+PERIOD*n+(LAST,)):
        r = 6+12*i
        a, b = (EVENS, ODDS) if i in (0, 5*n+1) else (A, B)
        for j in range(12):
            q[r+j] = int(word[j] == "+")
            e = edge(r+j, r+(j+1) % 12)
            g.add_edge(*e)
            if j in cross:
                m.add(e)
        for j in range(6):
            e = edge(tip[j], r+a[j])
            g.add_edge(*e)
            wires.add(e)
            if j in ports:
                m.add(e)
        tip = [r+j for j in b]
    end = 30+60*n
    for j in range(6):
        g.add_edge(end+j, end+(j+1) % 6)
        q[end+j] = j % 2
        e = edge(tip[j], end+j)
        g.add_edge(*e)
        wires.add(e)
        if j != 5:
            m.add(e)
    return g, m, q, wires


# The final detour returns briefly to the last row of the previous block.
START = (0, 1, 8, 7, 6, 17)
BODY = (10, 9, 12, 13, 14, 15, 16, 17, 32, 31, 46, 45, 44, 43, 58, 57, 56, 55)
END = (10, 9, 16, 15, 7, 6, -9, -10, 4, 3, 13, 12, 1, 0, 11, 17)


def relay(n, g, m):
    p = list(START)
    for i in range(n):
        p.extend(18+60*i+x for x in BODY)
    p.extend(18+60*n+x for x in END)
    solution = exchange(g, m, p)
    check(nx.is_perfect_matching(g, solution))
    h = remainder(g, solution)
    check(sorted(map(len, nx.connected_components(h))) == [12, 60*n+24])
    # Read each piece with local numbering. A path is described
    # by its two ends and its number of vertices. Cycles have no ends.
    def pieces(start, size):
        patch = h.subgraph(range(start, start+size))
        return sorted((sorted(x-start for x in c if patch.degree[x] == 1), len(c))
                      for c in nx.connected_components(patch))
    check(pieces(0, 18) == [([7, 17], 18)])
    for i in range(n-1):
        check(pieces(18+60*i, 60) == [([0, 55], 16), ([10, 57], 44)])
    check(pieces(18+60*(n-1), 78) == [([], 12), ([0, 10], 66)])
    return solution


def verify(n):
    g, m, q, wires = tube(n)
    d = geometry(g)
    size = 36+60*n
    check(len(g) == size and nx.node_connectivity(d) == 5)
    check(short_separators(g, d) == {(5, (5, size-5)): 12+10*n})
    state(g, m)
    h = remainder(g, m)
    check(all(q[x] != q[y] for x, y in h.edges()))
    check([x for x in sorted(g) if h.degree[x] == 3] == [0, size-1])
    strand = nx.shortest_path(h, 0, size-1)
    check(len(strand) == 26+60*n and set(edges(strand)) == {edge(*e) for e in nx.bridges(h)})
    # A perfect matching picked from the geometry alone. The remainder
    # consists of the original even rings; no sign choices are guessed.
    r = state(g, wires)
    check(nx.is_perfect_matching(g, wires))
    check(sorted(map(len, nx.connected_components(remainder(g, wires)))) == [6, 6]+[12]*(5*n+2))
    path_result = relay(n, g, m)
    route_sign = state(g, path_result)
    changes = {edge(x, y) for x, y in pairwise(strand) if r[x] == r[y]}
    check(changes <= wires-m)
    for i in range(n):
        base = 18+60*i
        cut = {(base+x, base+12+y) for x, y in zip(B, A)}
        shore = set(range(base+12))
        check(len(shore) % 2 == 0 and len(cut & m) == 3)
        check(cut == {edge(x, y) for x, y in g.edges() if (x in shore) != (y in shore)})
        patch = strand[strand.index(base):][:22]
        check(set(patch) == set(range(base, base+24))-{base+14, base+15})
        for x, _ in cut:
            (y,) = [v for v in g[x] if edge(x, v) in m]
            check(x in patch and y in patch and q[x] == q[y])
        check(changes & edges(patch))
        check(any(route_sign[x] == route_sign[y] for x, y in pairwise(patch)))
    print(size, "vertices,", n, "forced intervals on one strand,", len(changes),
          "changes in the all-wire completion")


if __name__ == "__main__":
    for length in (1, 2, 5):
        verify(length)
