"""Identify the shells and route one joint colouring through all their physical edges."""

from collections import Counter
from itertools import combinations

import networkx as nx

from augment import check, edge
from phase_shore import LIVE, MOUTH, NORTH, SOUTH, tubes


def shift(word, d):
    i = d % len(word)
    return word[i:] + word[:i]


def common(w, v):
    """Two equal or adjacent-interchanged rows. Keep both incoming carries."""
    for start in range(3):
        states = {(start, start): ((), (start,), (start,))}
        for x, y in zip(w, v, strict=True):
            new = {}
            for out, c, d in states.values():
                if x == c[-1] or y == d[-1]:
                    continue
                for a in sorted({x, c[-1]} & {y, d[-1]}):
                    b, e = x ^ c[-1] ^ a, y ^ d[-1] ^ a
                    new[b, e] = (out+(a,), c+(b,), d+(e,))
            states = new
        if (start, start) in states:
            u, c, d = states[start, start]
            return u, c[:-1], d[:-1]
    raise ValueError("no common output")


def route(w, v, rings):
    """Two layers compose to a transposition followed by a one-position shift."""
    check(Counter(w) == Counter(v) and len(set(w)) == 3)
    k = len(w)
    check(rings >= k*(k-1))
    steps = []
    if rings % 2:
        u, carry, _ = common(w, w)
        steps.append((w, carry, u))
        w = u
    target = shift(v, -(rings//2))
    arr = list(w)
    swaps = []
    for i, t in enumerate(target):
        j = arr.index(t, i)
        for pos in range(j, i, -1):
            arr[pos], arr[pos-1] = arr[pos-1], arr[pos]
            swaps.append(pos-1)
    check(tuple(arr) == target)
    for count in range(rings//2):
        new = list(w)
        if count < len(swaps):
            a = (swaps[count]-count) % k
            b = (a+1) % k
            new[a], new[b] = new[b], new[a]
        u, c, d = common(w, new)
        reverse = tuple(3 ^ t ^ x for t, x in zip(d, new, strict=True))
        steps.extend([(w, c, u), (u, reverse, shift(tuple(new), 1))])
        w = steps[-1][-1]
    check(w == v)
    return steps, len(swaps)

def profile(g, src, seed, rings):
    """Check all level requirements. Only the initial rim is ordered as input."""
    k = len(seed)
    top = 2*rings+1
    h = {x: min(d, top) for x, d in nx.multi_source_dijkstra_path_length(g, src).items()}
    check(len(h) == len(g) and k >= 5 and len(set(seed)) == k)
    check(nx.check_planarity(g)[0] and set(dict(g.degree()).values()) == {3})
    check(all(abs(h[x]-h[y]) <= 1 for x, y in g.edges()))
    check(set(seed) == {x for x in g if h[x] == 1})
    check(all(sum(h[x] == j for x in g) >= k for j in range(1, top, 2)))

    def nexts(x, step):
        return {y for y in g[x] if h[y] == h[x]+step}

    def one(s):
        check(len(s) == 1)
        return next(iter(s))

    for v in g:
        if 0 < h[v] < top:
            check(nexts(v, -1) and nexts(v, 1))
        if h[v] % 2 and h[v] < top-2:
            for x, y in combinations(nexts(v, 1), 2):
                check(any(nexts(d, 1) & nexts(e, 1)
                          for d in nexts(x, 1) for e in nexts(y, 1)))
    deck, lower = [], seed
    for _ in range(rings):
        upper = tuple(one(nexts(a, 1) & nexts(b, 1))
                      for a, b in zip(lower, shift(lower, 1), strict=True))
        deck.append((lower, upper))
        lower = tuple(one(nexts(x, 1)) for x in upper)
    check({x for pair in deck for layer in pair for x in layer}
          == {x for x in g if 0 < h[x] < top})
    return deck, tuple(one(nexts(x, -1)) for x in seed), lower


def even_cap(rings):
    """All six strips initially have the same colour at both ends."""
    k = 6
    g, ink = nx.Graph(), {}
    for u in (0, k):
        for i in range(k):
            e = edge(u+i, u+(i+1) % k)
            g.add_edge(*e)
            ink[e] = 1 + i % 2
    src = set(range(k))
    prev = tuple(range(k))
    for j in range(rings):
        block = 2*k*(j+1)
        for i in range(2*k):
            g.add_edge(block+i, block+(i+1) % (2*k))
        for i, x in enumerate(prev):
            g.add_edge(x, block+2*i)
        prev = tuple(block+2*i+1 for i in range(k))
    for i, x in enumerate(prev):
        g.add_edge(x, k+(-i) % k)
    deck, left, right = profile(g, src, tuple(range(12, 24, 2)), rings)
    for cap, inner in ((left, deck[0][0]), (right, deck[-1][1])):
        for i, j in zip(cap, inner, strict=True):
            ink[edge(i, j)] = 0
        for new in (1, 2):
            h = nx.Graph(e for e, a in ink.items() if a in (0, new) and set(e) & set(cap))
            select = next(s for s in nx.connected_components(h)
                          if len(set(inner) & s) == 2
                          and all(ink[edge(i, j)] == 0 for i, j in h.edges(s)
                                  if i in inner or j in inner))
            for i, j in h.edges(select):
                ink[edge(i, j)] ^= new
    return g, ink, deck, left, right


def nine_cap(rings):
    """Use the unlike 19-vertex cap fields of the nine-wire example."""
    g = tubes(rings, 0)[0]
    deck, left, right = profile(g, set(range(19)), tuple(range(38, 56, 2)), rings)
    ink = {}
    for a, pairs, use, shaft in ((0, NORTH, 6, deck[0][0]), (19, SOUTH, 1, deck[-1][1])):
        h = g.subgraph(range(a, a+19)).copy()
        first = {(a+i, a+j) for i, j in pairs}
        for e in first:
            ink[e] = 0
        h.remove_edges_from(first)
        h.remove_node(a+MOUTH[use])
        for i, j in nx.max_weight_matching(h, maxcardinality=True):
            ink[edge(i, j)] = 1
        for i, j in g.subgraph(range(a, a+19)).edges:
            ink.setdefault(edge(i, j), 2)
        for i, x in enumerate(shaft):
            j = i if not a else -i % 9
            ink[edge(a+MOUTH[j], x)] = 0 if i not in LIVE else (1 if j == use else 2)
    return g, ink, deck, left, right


def check_stack(make, rings):
    g, ink, deck, left, right = make(rings)

    def wire(u, v):
        return tuple(ink[edge(i, j)] for i, j in zip(u, v, strict=True))

    def insert(i, j, colour):
        check(g.has_edge(i, j) and ink.setdefault(edge(i, j), colour) == colour)

    start = wire(left, deck[0][0])
    stop = wire(right, deck[-1][1])
    steps, swaps = route(start, stop, rings)
    for j, (x, y) in enumerate(deck):
        w, c, u = steps[j]
        prev = left if j == 0 else deck[j-1][1]
        after = right if j+1 == rings else deck[j+1][0]
        for i in range(len(x)):
            insert(prev[i], x[i], w[i])
            insert(y[i-1], x[i], c[i])
            insert(x[i], y[i], 3 ^ w[i] ^ c[i])
            insert(y[i], after[i], u[i])
    check(len(ink) == g.size() and
          all({ink[edge(i, j)] for j in g[i]} == {0, 1, 2} for i in g))
    print(len(g), "vertices", rings, "rings", start, "to", stop, "adjacent swaps", swaps)


if __name__ == "__main__":
    check_stack(even_cap, 31)
    check_stack(nine_cap, 72)
