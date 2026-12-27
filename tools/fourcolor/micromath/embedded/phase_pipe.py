"""Two equal-arm starts and three sharp costs at one opened spoke."""

import networkx as nx

from augment import check, edge, geometry, short_separators
from four_port import Opening


def strip(length):
    """Use consecutive numbers around the polygons, beginning with the 5-cycle."""
    n = length - 1
    check(n >= 1)
    g = nx.Graph()
    p = {}
    gap = (0, 5)

    def put(i, j, a):
        e = edge(i, j)
        check(e not in p)
        g.add_edge(i, j)
        p[e] = a

    # Red, blue, purple are 1, 2, 3 respectively.
    for offset, size in [(0, 5), (5, 11), *((16+12*j, 12) for j in range(n)),
                         (16+12*n, 6)]:
        for i in range(size):
            put(offset+i, offset+(i+1) % size, 2+i % 2)
    for i in range(5):
        put(i, 5+2*i, 1 if i else 0)
    for j in range(length):
        for i in range(6):
            lower = 5+min(2*i+1, 10) if j == 0 else 16+12*(j-1)+2*i+1
            upper = 16+12*j+(i if j == n else 2*i)
            put(lower, upper, 1)
    check(len(g) == 12*length+10 and len(p) == 18*length+15)
    check(all(g.degree(x) == 3 for x in g))
    dual = geometry(g)
    check(len(dual) == 6*length+7)
    check(set(dict(dual.degree()).values()) == {5, 6})
    check(short_separators(g, dual) == {(5, (5, len(g)-5)): 12})
    sizes, = [sorted([len(dual[x]), len(dual[y])]) for x, y, e in dual.edges(data=True)
              if e["primal"] == gap]
    check(sizes == [5, 6])
    op = Opening(g, gap)
    return op, bytes(p[e] for e in op.edges)


def paired(op, t):
    check(not op.verify(t) and op.word(t) == (2, 2, 2, 2))
    matchings = [{e for e, v in zip(op.edges, t, strict=True) if v == c} | {op.mark}
                 for c in (1, 3)]
    check(matchings[0] & matchings[1] == {op.mark})
    check(all(nx.is_perfect_matching(op.g, m) for m in matchings))


def follow(op, t, fixed, start, size, exit_expected):
    piece, = [p for p in op.physical(t, fixed) if op.index[edge(*start)] in p]
    check(len(piece) == size)
    check(piece - {op.index[edge(*start)]} not in op.physical(t, fixed))
    q = op.replay(t, fixed, piece)
    check(op.verify(q) == exit_expected)
    return q


def replay(length):
    op, t = strip(length)
    paired(op, t)
    direct = follow(op, t, 3, (0, 1), 4*length+3, True)
    check(op.word(direct) == (1, 2, 1, 2))
    n = length-1
    if n % 2 == 0:
        q = 16+12*n
        t = follow(op, t, 1, (q, q+1), 6, False)
    slant = follow(op, t, 2, (14, 15), 4*length, False)
    paired(op, slant)
    short = follow(op, slant, 3, (0, 4), 5, True)
    check(op.word(short) == (2, 1, 2, 1))
    print("joins", length, "vertices", len(op.g), "one step", 4*length+3,
          "width", 4*length, "best start", 5)


if __name__ == "__main__":
    for length in (2, 3, 10, 31):
        replay(length)
