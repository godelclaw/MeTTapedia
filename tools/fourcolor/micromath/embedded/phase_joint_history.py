"""Join two matching changes and a final disjoint partner across seven edges.

The three triangulations and the order on each nine-cycle come from
phase_nine_choice. Only the starting matching H and the first common
edge are prescribed. Each side generates its witnesses independently.
The last check compares the reconstructed walks to whole-graph search.
"""

from collections import defaultdict
from itertools import product

import networkx as nx

from augment import check, edge, remainder
from four_port import dual, inputs
from phase_barriers import options
from phase_nine_choice import START, ROWS, finishes


def covers(adj, fixed, left, budget):
    if not left:
        yield frozenset()
        return
    u = min(left, key=lambda v: (len(left & adj[v]), v))
    for v in sorted(left & adj[u]):
        e = edge(u, v)
        rest = budget - (e in fixed)
        if rest >= 0:
            for matching in covers(adj, fixed, left-{u, v}, rest):
                yield matching | {e}


def partial(sub, ports, fixed, budget, force=None):
    """The overlap budget counts common edges beyond any forced edge."""
    adj = {i: set(sub[i]) for i in sub}
    endpoints = [i if i in sub else j for i, j in ports]
    forced = {force} if force else set()
    if force:
        check(force in fixed and sub.has_edge(*force) and budget == 0)
    for mask in range(1 << len(ports)):
        hit = {k for k in range(len(ports)) if mask >> k & 1}
        selected = {endpoints[k] for k in hit}
        paid = sum(ports[k] in fixed for k in hit)
        if len(selected) != len(hit) or paid > budget or len(selected) % 2 != len(sub) % 2:
            continue
        left = set(sub)-selected
        if force:
            if not set(force) <= left:
                continue
            left -= set(force)
        cross = {ports[k] for k in hit}
        for match in covers(adj, fixed, left, budget-paid):
            yield mask, match | cross | forced


def completions(sub, ports, n):
    """Select a disjoint matching on paths and circuits off N."""
    outer = defaultdict(set)
    for k, e in enumerate(ports):
        if e not in n:
            i, j = e
            outer[i if i in sub else j].add(k)
    choices = [(0, frozenset())]
    rest = remainder(sub, n)
    for part in nx.connected_components(rest):
        ends = [(i, k) for i in part for k in outer[i]]
        if not ends:
            if len(part) % 2:
                return
            cycle = nx.find_cycle(rest, source=min(part))
            check(len(cycle) == len(part))
            # The other alternating phase has the same boundary.
            local = [(0, {edge(i, j) for i, j in cycle[::2]})]
        else:
            (i, k), (j, l) = ends
            path = nx.shortest_path(rest, i, j)
            check(len(path) == len(part))
            links = [edge(a, b) for a, b in zip(path, path[1:])]
            local = []
            for first in (0, 1):
                last = first ^ (len(path) % 2)
                cross = (first << k) | (last << l)
                taken = set(links[first::2])
                if first:
                    taken.add(ports[k])
                if last:
                    taken.add(ports[l])
                local.append((cross, taken))
        choices = [(a | b, f | h) for (a, f), (b, h) in product(choices, local)]
    yield from choices


def signatures(sub, ports, h, mark=None):
    """If the first mark is internal here, also pay for seam overlaps here."""
    rows = defaultdict(set)
    for a, m in partial(sub, ports, h, 0, mark):
        for b, n in partial(sub, ports, m, 1):
            paid = len(m & n)
            if mark is None:
                paid -= (a & b).bit_count()
            flag = paid if mark else 1-paid
            check(flag in (0, 1))
            for c, t in completions(sub, ports, n):
                rows[a, b, flag, c].add((m, n, t))
    return rows


def pack(word, omit):
    """Erase the same position in each crossing mask."""
    def drop(mask):
        return (mask & ((1 << omit) - 1)) | ((mask >> (omit + 1)) << omit)

    a, b, paid, c = word
    return drop(a), drop(b), paid, drop(c)


# Distinct local rows, common rows and complete ordered pairs (M, N).
EXPECTED = (
    ((128, 604, 0, 0), (150, 604, 6, 5)),
    ((128, 674, 4, 1), (150, 674, 0, 0)),
    ((150, 614, 0, 0), (128, 614, 0, 0)),
)


def replay(n):
    a, b, x, first, _ = START[n]
    g = dual(ROWS[n])
    f, h = map(frozenset, inputs(g, [a, b]))
    rim = [i for i, j in nx.find_cycle(remainder(g, f), source=x)]
    if rim[1] != first:
        rim = rim[:1] + rim[1:][::-1]
    core = set(rim)
    ports = [edge(i, j) for i in rim for j in g[i] if j not in core]
    check(len(ports) == 7)
    outside = signatures(g.subgraph(set(g)-core), ports, h)
    for idx, k in enumerate((3, 5)):
        e = edge(rim[k], rim[k+1])
        check(e in h and e in g.edges)
        inside = signatures(g.subgraph(core), ports, h, e)
        shared = sorted(inside.keys() & outside.keys())
        rows = inside.keys() | outside.keys()
        for omit in range(7):
            check(len({pack(word, omit) for word in rows}) == len(rows))
        paths = set()
        for word in shared:
            for (p, q, r), (u, v, w) in product(inside[word], outside[word]):
                m, z, t = p | u, q | v, r | w
                check(all(nx.is_perfect_matching(g, i) for i in (m, z, t)))
                check(h & m == {e} and len(m & z) == 1 and not z & t)
                paths.add((m, z))
        expected = {(m, z) for m in dict(options(g, h))[e] for _, z in finishes(g, m)}
        check(expected == paths)
        counts = len(inside), len(outside), len(shared), len(paths)
        check(counts == EXPECTED[n][idx])
        print(n, k, *counts)
        if n == 0 and k == 3:
            # The exterior can meet either remaining request separately.
            check((112, 1, 1, 62) in inside)
            check((112, 1, 0, 62) in outside)
            check(any(row[:3] == (112, 1, 1) for row in outside))
            check(not shared)


if __name__ == "__main__":
    for n in range(3):
        replay(n)
