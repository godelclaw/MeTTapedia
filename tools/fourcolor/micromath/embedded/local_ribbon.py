"""Reproduce the two-outlet exchange, including the 32-vertex neutral trap.

The 28-vertex example was selected from plantri (Brinkmann and McKay).
All choices are made in the *old* graph, with every optimum optional
matching retained until the two joint requests are known.
"""
import networkx as nx

from augment import check, edge, geometry, short_separators
from local_reach import all_matchings, members, signs
from local_trap import GRAPH, START

UPPER = ((1, 2, 3), (4, 5), (6, 7), (8, 9), (9, 10), (6, 11), (12,), (13, 14),
         (14, 15), (16,), (17, 18), (18, 19), (13, 19), (20,), (21,), (16, 22),
         (17,), (23,), (24,), (25,), (21, 26), (22,), (27,), (24, 27), (25,),
         (26,), (27,), ())


def mandatory(edges, p):
    return {e for e in edges if (p >> e[0] ^ p >> e[1]) & 1 == 0}


def exchange(g, p, cuts):
    n = len(g)
    check(set(short_separators(g, geometry(g))) == {(5, (5, n-5))})
    edges = sorted(edge(*e) for e in g.edges)

    def vertices(m):
        return {v for e in m for v in e}

    def mask(m):
        return sum(1 << edges.index(e) for e in m)

    def legal(field, m):
        return all((field >> i ^ field >> j) & 1 for i, j in set(edges) - m) and (
            field ^ ((1 << n) - 1 if field & 1 else 0)) in signs(g, edges, mask(m))

    def optimum(field):
        fixed = mandatory(edges, field)
        check(nx.is_matching(g, fixed))
        loose = g.subgraph(set(g) - vertices(fixed))
        rest = list(all_matchings(loose, edges))
        best = max(m.bit_count() for m in rest)
        return [fixed | {edges[i] for i in members(m)} for m in rest if m.bit_count() == best]

    steps = []
    for x, y, strand in cuts:
        fixed = mandatory(edges, p)
        opts = optimum(p)
        tips = {x, y}
        inside = set(strand)
        check(inside.isdisjoint(tips) and len(inside) >= 3 and (p >> x ^ p >> y) & 1)
        check(nx.is_simple_path(g, (x, *strand, y)))
        contacts = {edge(x, strand[0]), edge(y, strand[-1])}
        boundary = {e for e in edges if len(inside.intersection(e)) == 1}
        check(boundary - fixed == contacts)
        check(all(not set(e) <= inside for e in fixed if strand[0] in e or strand[-1] in e))
        check(len(boundary) >= 5)
        m = next(m for m in opts if set(g) - vertices(m) == tips)
        check(legal(p, m))
        if not steps and g is GRAPH:
            check(mask(m) == START)
        q = p ^ sum(1 << i for i in strand)
        new = mandatory(edges, q)
        check(new - fixed == contacts and len(new) < len(fixed))
        padded = {e for e in m if vertices(contacts).isdisjoint(e)} | contacts
        check(len(padded) >= len(m) and nx.is_matching(g, padded) and new <= padded)
        check(legal(q, padded))
        steps.append((len(fixed), n - 2*len(m)))
        p = q
    terminal, = optimum(p)
    check(nx.is_perfect_matching(g, terminal) and legal(p, terminal))
    steps.append((len(mandatory(edges, p)), 0))
    print(n, 'vertices, (compulsory edges, deficiency)', steps)
    return steps


if __name__ == '__main__':
    small = nx.Graph((i, j) for i, row in enumerate(UPPER) for j in row)
    check(exchange(small, 178046666, [(24, 6, (18, 11, 19, 12))]) == [(10, 2), (8, 0)])
    check(exchange(GRAPH, 1834100646, [(20, 31, (19, 27, 28, 29)),
                                       (4, 13, (1, 0, 2, 6))]) == [(12, 2), (10, 2), (8, 0)])
