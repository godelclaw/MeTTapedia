"""Moving a mark and selecting simultaneous openings on four saved spheres.

All edge names are primal. The same field is read in both graphs.
The first test enumerates lifts only in the single-gap trial. The second
tests every permitted matching and constructs a complete repair.
"""

from collections import Counter

import networkx as nx

from augment import perfect, remainder
from four_port import ORBIT, RETURN, SQUARE, TRAPPED, Opening, chart, check, dual, edge, inputs
from phase_chord import network, verify
from phase_overlap import MARK, MASKS, ROWS
from port_dual import Dual


SITES = (
    (SQUARE, (9, 21), (86277899310021661755154, 189532911248690653698241), [5, 8]),
    (ORBIT, (35, 37), (834762772814806132069921, 1257090704187621778942218), [5, 5]),
    (RETURN, (1, 3), TRAPPED, [5, 5]),
    (ROWS, MARK, MASKS, [5, 5]),
)
DIRS = (1, 2, 3)


def field(arcs, p):
    return {e: p[i] ^ p[j] for e, (i, j) in arcs.items()}


def support(arcs, p, a):
    # All comparisons that a change in direction a must control.
    h = nx.Graph()
    h.add_nodes_from(range(len(p)))
    h.add_edges_from(y for y in arcs.values() if p[y[0]] ^ p[y[1]] in (0, a))
    return h


def trace(g, arcs, m, p, a):
    outside = {i for i, x in enumerate(p) if p[arcs[m][0]] ^ x not in (0, a)}
    h = nx.Graph()
    h.add_nodes_from(g)
    h.add_edges_from(e for e, y in arcs.items() if outside.intersection(y))
    part = {x: i for i, c in enumerate(nx.connected_components(h)) for x in c}
    ends = {part[x] for x in m}
    check(len(ends) == 2)
    check({i for i, n in Counter(part.values()).items() if n % 2} == ends)
    return {e for e in arcs if {part[x] for x in e} == ends}


def change(g, arcs, m, p, a, n):
    # Drop both comparisons, switch the whole component at the first port.
    k = support(arcs, p, a)
    k.remove_edge(*arcs[m])
    if n is not None:
        check(n != m)
        u, v = arcs[n]
        if k.has_edge(u, v):
            k.remove_edge(u, v)
    x, y = arcs[m]
    w = nx.node_connected_component(k, x)
    if y in w:
        return None
    q = tuple(z ^ a if i in w else z for i, z in enumerate(p))
    verify(g, field(arcs, q), {n} if n is not None else set())
    return q


def moves(g, arcs, m, p):
    for a in DIRS:
        border = trace(g, arcs, m, p, a)
        check(change(g, arcs, m, p, a, None) is None)
        for n in arcs:
            if n != m:
                check((change(g, arcs, m, p, a, n) is not None) == (n in border))


def single_gap_test(g, arcs, m, p):
    counts = []
    for a in DIRS:
        # Prescribing the new gap fixes the difference across every
        # edge of the support graph. All remaining choices are one
        # translation by 0 or a per component, including isolated points.
        parts = list(nx.connected_components(support(arcs, p, a)))
        lifts = set()
        for n in trace(g, arcs, m, p, a):
            q = change(g, arcs, m, p, a, n) if n != m else p
            for mask in range(1 << len(parts)):
                w = list(q)
                for j, part in enumerate(parts):
                    if mask >> j & 1:
                        for i in part:
                            w[i] ^= a
                verify(g, field(arcs, w), {n})
                check(not any(nx.is_bipartite(support(arcs, w, b)) for b in DIRS))
                lifts.add(tuple(w))
        counts.append(len(lifts))
    check(counts == [112, 112, 4])
    print("single-gap labelled lifts, none finish in one further direction", counts)


def choices(g, arcs, m, p, a):
    f = field(arcs, p)
    blocked = {i for e, y in arcs.items() if set(m).intersection(e) for i in y}
    check(len(blocked) == 4)
    pentagons = [i for i in range(len(p)) if i not in blocked and
                 sum(i in y for y in arcs.values()) == 5]
    check(len(pentagons) >= 8)
    offers = set()
    for i in pentagons:
        rim = [e for e, y in arcs.items() if i in y]
        counts = Counter(f[e] for e in rim)
        check(sorted(counts.values()) == [1, 2, 2] and 0 not in counts)
        if counts[a] == 1:
            offers.update(e for e in rim if f[e] == a)
    free = network(g, f, a)
    part = {x: i for i, c in enumerate(nx.connected_components(free)) for x in c}
    chords = {e for e, z in f.items() if z == a and part[e[0]] == part[e[1]]}
    by_arc = {edge(*y): e for e, y in arcs.items()}
    check(len(by_arc) == len(arcs))
    bridges = {by_arc[edge(*l)] for l in nx.bridges(support(arcs, p, a))}
    check(chords == bridges - {m} and offers <= chords)
    return offers, chords


def construct(g, m, f, a, chosen, rest):
    b = next(x for x in DIRS if x != a)
    h = {e: (0 if e in chosen else a) ^ (0 if z in (0, a) else b)
         for e, z in f.items()}
    gaps = {e for e in chosen if f[e] == a}
    verify(g, h, gaps | {m})
    w = dict.fromkeys(chosen, b)
    for cycle in nx.cycle_basis(rest):
        for j, v in enumerate(cycle):
            w[edge(cycle[j-1], v)] = a ^ (j % 2 * b)
    verify(g, w, set())
    check({f[e] ^ h[e] for e in f} <= {0, a})
    check({h[e] ^ w[e] for e in f} <= {0, b})
    return sorted(gaps)


def finish(g, arcs, m, p, a):
    # Exact criterion of LocalPortOddFinish. All first-round lifts
    # are allowed, including translations on untouched components.
    offers, chords = choices(g, arcs, m, p, a)
    f = field(arcs, p)
    j = nx.Graph()
    j.add_nodes_from(g)
    j.add_edges_from(e for e in f if f[e] != a or e in chords)
    good = local = 0
    best = None
    for chosen in perfect(j, set(g)):
        if m not in chosen:
            continue
        check(nx.is_perfect_matching(g, chosen))
        rest = remainder(g, chosen)
        if nx.is_bipartite(rest):
            good += 1
            gaps = construct(g, m, f, a, chosen, rest)
            check(set(gaps) <= chords)
            local += set(gaps) <= offers
            if best is None or (len(gaps), gaps) < (len(best), best):
                best = gaps
    return len(offers), len(chords), local, good, best


def main():
    for rows, m, masks, geometry in SITES:
        g = dual(rows)
        chart(g, m, geometry)
        op = Opening(g, m)
        d = Dual(op)
        p = tuple(d.lift(op.start(*inputs(g, masks))))
        arcs = dict(zip(op.edges, d.arcs, strict=True))
        arcs[m] = (d.u, d.v)
        verify(g, field(arcs, p), {m})
        moves(g, arcs, m, p)
        result = [finish(g, arcs, m, p, a) for a in DIRS]
        check(max(r[0] for r in result) >= 2 and max(r[3] for r in result) > 0)
        print(m, "offers, chords, successful matchings by allowance, smallest opening", result)
        if rows is SQUARE:
            single_gap_test(g, arcs, m, p)
        if rows is RETURN:
            q = change(g, arcs, m, p, 2, (39, 40))
            check(q is not None and change(g, arcs, (39, 40), q, 3, None) is not None)
        if rows is ROWS:
            check([r[2] for r in result] == [0, 0, 0])
            check([r[3] for r in result] == [77, 0, 41])
            check(min(len(r[4]) for r in result if r[4] is not None) == 2)


if __name__ == "__main__":
    main()
