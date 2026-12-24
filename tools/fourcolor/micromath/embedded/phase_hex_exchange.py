"""Reopen the chord of each tight nine-cycle from phase_nine_choice.

The new pair is chosen afresh. Count unordered pairs once, even when
both matchings can finish. Test whether a whole alternating component
exchange leaves the hexagonal detour free.
"""

import networkx as nx

from augment import check, edge, geometry, remainder
from four_port import Opening, dual, inputs
from phase_nine_choice import ROWS, START, ready


def fresh(g, mark):
    """Enumerate pairs meeting just at the mark by proper triple completion."""
    op = Opening(g, mark)
    field = [0]*len(op.edges)
    for side in op.sides:
        for i in side:
            field[i] = 3

    def complete(t):
        choice = None
        for tri in op.triples:
            free = [i for i in tri if not t[i]]
            used = {t[i] for i in tri if t[i]}
            if len(used) + len(free) != 3:
                return
            if free and (choice is None or len(free) < len(choice[0])):
                choice = free, used
        if choice is None:
            f, h = (frozenset({mark} | {op.edges[i] for i, v in enumerate(t) if v == c})
                    for c in (1, 2))
            check(op.start(f, h) == bytes(t))
            if min(f-h) < min(h-f):
                yield f, h
            return
        free, used = choice
        for c in sorted({1, 2, 3} - used):
            u = t.copy()
            u[free[0]] = c
            yield from complete(u)

    yield from complete(field)


# Unordered pairs, distinct matchings, ready matchings, 2+2 pairs,
# 2+2 pairs on distinct components, and newly successful pairs.
EXPECTED = ((209, 209, 82, 40, 20, 2),
            (182, 190, 82, 62, 26, 9),
            (229, 253, 143, 103, 39, 4))


def replay(n):
    a, b, x, first, _ = START[n]
    g = dual(ROWS[n])
    d = geometry(g)
    f, h = map(frozenset, inputs(g, [a, b]))
    rim = [i for i, j in nx.find_cycle(remainder(g, f), source=x)]
    if rim[1] != first:
        rim = rim[:1] + rim[1:][::-1]
    core = set(rim)
    chord, = [e for e in f if set(e) <= core]
    faces = {z["primal"]: sorted([len(d[i]), len(d[j])]) for i, j, z in d.edges(data=True)}
    check(len(rim) == 9 and faces[chord] == [5, 6])
    start, = [k for k in range(9) if edge(rim[k], rim[(k+4) % 9]) == chord]
    i, j, k, l = [rim[(start+t) % 9] for t in (5, 6, 7, 8)]
    arc = [rim[(start+t) % 9] for t in (1, 2, 3)] + [i, j, k, l]
    ports = [next(edge(u, v) for v in g[u] if v not in core) for u in arc]
    check(len(set(ports)) == 7)

    def mask(m):
        return tuple(int(e in m) for e in ports)

    pairs = list(fresh(g, chord))
    check(len(pairs) == len(set(pairs)))
    choices = {m for pair in pairs for m in pair}
    good = {m for m in choices if ready(g, m)}
    check(all(mask(m) not in (mask(f), mask(h)) for m in choices))
    equal = split = new = 0
    for m, z in pairs:
        if sorted([sum(mask(q)[3:]) for q in (m, z)]) != [2, 2]:
            continue
        equal += 1
        check(sorted([mask(q)[3:] for q in (m, z)]) == [(0, 0, 1, 1), (1, 1, 0, 0)])
        overlay = nx.Graph()
        overlay.add_edges_from(m ^ z)
        comp = nx.node_connected_component(overlay, i)
        check(j in comp and ((k in comp) == (l in comp)))
        if l in comp:
            continue
        split += 1
        delta = {e for e in m ^ z if e[0] in comp}
        check(delta and all(v in comp for _, v in delta))
        r, s = m ^ delta, z ^ delta
        check(r & s == {chord} and r in choices and s in choices)
        check((r, s) in pairs or (s, r) in pairs)
        check(any(mask(q)[3:] == (1, 1, 1, 1) and q in good for q in (r, s)))
        if m not in good and z not in good:
            new += 1
    counts = len(pairs), len(choices), len(good), equal, split, new
    check(counts == EXPECTED[n])
    print(n, chord, *counts)


if __name__ == "__main__":
    for n in range(3):
        replay(n)
