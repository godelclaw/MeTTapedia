"""Two obstructions on the same sphere and the exterior cycles that undo them."""

from operator import xor

import networkx as nx

from augment import check, edge, geometry, remainder, short_separators
from four_port import dual
from phase_nine_choice import ready
from phase_opposite_law import joins, solve
from phase_splice import ROWS


HEXAGON = (3, 1, 6, 10, 12, 11)
OCTAGON = (2, 8, 9, 5, 0, 1, 3, 4)


def ring(w):
    return [edge(i, j) for i, j in zip(w, w[1:]+w[:1])]


def inspect(g, w, m):
    check(nx.is_perfect_matching(g.subgraph(set(g)-set(w)), m))
    ports = w if len(w) == 6 else (w[1], w[2], w[3], w[7], w[6], w[5])
    ext = remainder(g, m)
    ext.remove_edges_from(list(g.subgraph(w).edges))
    ext.remove_nodes_from(set(w)-set(ports))
    check(all(len(ext[i]) == 2-(i in ports) for i in ext))

    stubs, ids, paths, cycles, remote = {}, {}, [], [], []
    for c in nx.connected_components(ext):
        ends = sorted(c.intersection(ports))
        if not ends:
            if len(c) % 2:
                remote.append(len(c))
            cycles.append(nx.find_cycle(ext, source=min(c)))
            continue
        i, j = ends
        path = nx.shortest_path(ext, i, j)
        check(set(path) == c)
        ids[i] = ids[j] = len(paths)
        stubs[i], stubs[j] = 0, len(path) % 2
        paths.append(path)
    check(len(paths) == 3)
    p = [ids[i] for i in ports]
    t = [stubs[i] for i in ports]
    bad = [p[i] == p[(i+1) % 6] and t[i] != t[(i+1) % 6] for i in range(6)]
    opposite = any(bad[i] and bad[i+3] for i in range(3))
    successes = 0
    for side in (0, 1):
        switches = solve(p, t, side, xor, 0)
        chosen = [s ^ switches[i] for i, s in zip(p, t)]
        ok = not remote and all(chosen[i] == chosen[j] for i, j in joins(side))
        take = 1-side if len(w) == 6 else side
        full = m | set(ring(w)[take::2])
        check(nx.is_perfect_matching(g, full) and ready(g, full) == ok)
        if not ok:
            continue
        successes += 1
        ink = {e: 2 for e in full}
        for i, path in enumerate(paths):
            for k, (a, b) in enumerate(zip(path, path[1:])):
                ink[edge(a, b)] = switches[i] ^ (k % 2)
        for cycle in cycles:
            for k, (a, b) in enumerate(cycle):
                ink[edge(a, b)] = k % 2
        inner = remainder(g.subgraph(w), full)
        for i, j in joins(side):
            line = nx.shortest_path(inner, ports[i], ports[j])
            check(len(line) in (2, 4))
            for k, (a, b) in enumerate(zip(line, line[1:]), 1):
                ink[edge(a, b)] = chosen[i] ^ (k % 2)
        check(set(ink) == {edge(i, j) for i, j in g.edges()})
        check(all({ink[edge(i, j)] for j in g[i]} == {0, 1, 2} for i in g))

    check(bool(successes) == (not remote and not opposite))
    return sorted(remote), opposite, successes


def change(g, w, pairs, cycle, remote):
    m = set(pairs)
    check(inspect(g, w, m) == (remote, not remote, 0))
    check(set(w).isdisjoint(cycle) and len(cycle) == len(set(cycle)))
    check(len(cycle) % 2 == 0 and all(g.has_edge(*e) for e in ring(cycle)))
    check(all((e in m) != (ring(cycle)[i-1] in m) for i, e in enumerate(ring(cycle))))
    check(inspect(g, w, m ^ set(ring(cycle))) == ([], False, 1))
    print("rim", len(w), "remote" if remote else "opposite",
          "exchange length", len(cycle), "one successful filling")


def main():
    rows = list(ROWS)
    rows[5], rows[6] = (6, 8, 13), (9, 13, 14)
    g = dual(tuple(rows))
    d = geometry(g)
    check(len(g) == 30 and short_separators(g, d) == {(5, (5, 25)): 12})
    emb = nx.check_planarity(g)[1]
    faces = {frozenset(emb.traverse_face(i, j)) for i, j in emb.edges()}
    check(frozenset(HEXAGON) in faces and all(len(f) >= 5 for f in faces))
    check(any(len(f) == 5 and any({i, j} <= f for i, j in ring(HEXAGON)) for f in faces))
    check(frozenset(OCTAGON[:5]) in faces and frozenset(OCTAGON[4:]+OCTAGON[:1]) in faces)
    change(g, HEXAGON, [(0, 5), (2, 4), (7, 16), (8, 14), (9, 17), (13, 15),
                         (18, 19), (20, 24), (21, 27), (22, 23), (25, 26), (28, 29)],
           (2, 4, 13, 15, 14, 8), [9])
    change(g, HEXAGON, [(0, 2), (4, 13), (5, 7), (8, 9), (14, 21), (15, 25),
                         (16, 17), (18, 19), (20, 24), (22, 23), (26, 29), (27, 28)],
           (5, 7, 16, 17, 21, 14, 8, 9), [])
    change(g, OCTAGON, [(6, 10), (7, 16), (11, 12), (13, 20), (14, 15),
                         (17, 21), (18, 19), (22, 24), (23, 29), (25, 26), (27, 28)],
           (6, 7, 16, 17, 21, 27, 28, 19, 18, 10), [5])
    change(g, OCTAGON, [(6, 7), (10, 18), (11, 12), (13, 20), (14, 15),
                         (16, 19), (17, 21), (22, 24), (23, 29), (25, 26), (27, 28)],
           (16, 17, 21, 27, 28, 19), [])


if __name__ == "__main__":
    main()
