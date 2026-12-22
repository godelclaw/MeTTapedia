"""Branch and loop controls against complete matching witnesses.

Masks number undirected edges lexicographically, low bit first. Sign
masks use the vertex number as the bit index. No quotient by matching,
rank or phase is used in the direct checks.
"""

from itertools import combinations, product

import networkx as nx

from augment import check, edge
from local_reach import all_matchings, clash, compulsory, members


def prepare(g, fields):
    edges = sorted(edge(*e) for e in g.edges)
    req = [compulsory(edges, p) for p in fields]
    # Enumerate matchings without using the support or propagation laws.
    choices = list(all_matchings(g, edges))
    rows = [[m for m in choices if m & a == a] for a in req]
    check(all(rows))
    return edges, req, rows


def busy(edges, m):
    return {v for i in members(m) for v in edges[i]}


def update(edges, m, required):
    used = busy(edges, required)
    return required | sum(1 << i for i in members(m) if used.isdisjoint(edges[i]))


def exact_network(edges, req, rows, links):
    changes = {(a, b): clash(edges, req[a], req[b]) for a, b in links}
    choices = [set(row) for row in rows]
    # Direct intersection of all links on actual matching tuples.
    direct = {ms for ms in product(*rows)
              if all(ms[a] ^ ms[b] == need for (a, b), need in changes.items())}
    least = req.copy()
    while True:
        before = least.copy()
        for (a, b), stop in changes.items():
            least[a] |= least[b] & ~stop
            least[b] |= least[a] & ~stop
        if before == least:
            break
    if not all(m in row for m, row in zip(least, choices)):
        check(not direct)
        return direct
    used = set.union(*(busy(edges, a) for a in req))
    extra = {m & ~req[0] for m in rows[0] if not used & busy(edges, m & ~req[0])}
    check({tuple(base | w for base in least) for w in extra} == direct)
    check(all(len({m.bit_count() - b.bit_count() for m, b in zip(ms, least)}) == 1
              for ms in direct))
    return direct


def prism():
    g = nx.circular_ladder_graph(8)
    edges, req, rows = prepare(g, [9690, 11730, 26010, 23205])
    # Compute each branch relation from uncompressed pairs. All pair
    # relations can be glued at rank four, the triple cannot.
    feasible = []
    for i in (1, 2, 3):
        costs = {(m, n): (m ^ n).bit_count() for m in rows[0] for n in rows[i]}
        best = min(costs.values())
        check(best == clash(edges, req[0], req[i]).bit_count())
        feasible.append({m for (m, n), cost in costs.items() if cost == best})

    def rank(row):
        return min(len(g)-2*m.bit_count() for m in row)

    pair_costs = [rank(x & y) for x, y in combinations(feasible, 2)]
    triple = rank(set.intersection(*feasible))
    check(pair_costs == [4, 4, 4] and triple == 6)
    print("prism, best departure ranks", pair_costs, triple)


def loop(fields, expected):
    g = nx.dodecahedral_graph()
    edges, req, rows = prepare(g, fields)
    links = [(i-1 if i else len(req)-1, i) for i in range(len(req))]
    demands = [clash(edges, req[j], req[i]) for j, i in links]
    direct = exact_network(edges, req, rows, links)
    # Test every two-link window on its own with a shared middle state.
    for i in range(len(req)):
        j, k = (i-1) % len(req), (i+1) % len(req)
        check(any((m ^ demands[i]) in rows[j] and (m ^ demands[k]) in rows[k]
                  for m in rows[i]))

    def lap(m):
        out = []
        for a, row in zip(req, rows):
            m = update(edges, m, a)
            check(m in row)
            out.append(m)
        return out

    def edits(ms):
        return [ms[j] ^ ms[i] for j, i in links]

    first = lap(0)
    second = lap(first[-1])
    check(lap(second[-1]) == second)
    changed = edits(second)
    # Compare each edge separately against each possible closed history.
    support = set().union(*(set(members(m)) for m in changed))
    optimum = {j: sum(m >> j & 1 for m in changed) for j in support}
    total = sum(optimum.values())
    for ms in product(*rows):
        other = edits(ms)
        check(all(sum(m >> j & 1 for m in other) >= optimum[j] for j in support))

    cheapest = sum(m.bit_count() for m in demands)
    check((len(direct), cheapest, total) == expected)
    if not direct:
        odd = [edges[j] for j in range(len(edges)) if sum(m >> j & 1 for m in demands) % 2]
        check(odd == [(8, 9), (15, 16)] and cheapest + len(odd) == total)
    print("loop", fields, "exact histories", len(direct), "link sum", cheapest, "joint", total)


def regional(last_centre):
    """Two radius-two moves from one fixed bare maximum cut."""
    g = nx.dodecahedral_graph()
    edges, req, rows = prepare(g, (824982, 825042, 832722))
    start = req[0]
    # The twelve pentagons each need a missed cut edge. A single
    # edge accounts for only two pentagons.
    check(start.bit_count() == 6)

    def ball(c):
        dist = nx.single_source_shortest_path_length(g, c)
        return sum(1 << j for j, (u, v) in enumerate(edges) if max(dist[u], dist[v]) <= 2)

    permit = [ball(2), ball(last_centre)]
    check(all(clash(edges, a, b) & ~mask == 0
              for a, b, mask in zip(req, req[1:], permit)))
    mid = [m for m in rows[1] if not (m ^ start) & ~permit[0]]
    direct = {(m, n) for m in mid for n in rows[2] if not (m ^ n) & ~permit[1]}
    check(len(mid) == 6)

    full = (1 << len(edges))-1
    base = req.copy()
    # Along a path, forward and backward propagation suffice.
    for i, d in enumerate(permit):
        base[i+1] |= base[i] & ~d
    for i in reversed(range(len(permit))):
        base[i] |= base[i+1] & ~permit[i]
    if base[0] != start or any(m not in r for m, r in zip(base, rows)):
        check(not direct)
        print("centre", last_centre, "inconsistent propagated requirements")
        return set()

    cells = {}
    for j in members(full & ~base[-1]):
        sites = [2]
        while sites[-1] and not (permit[sites[-1]-1] >> j & 1):
            sites.append(sites[-1]-1)
        if 0 not in sites and all(busy(edges, base[i]).isdisjoint(edges[j]) for i in sites):
            cells[j] = sites
    residual = nx.Graph()
    residual.add_nodes_from(g)
    residual.add_edges_from(edges[j] for j in cells)
    lifted = {}
    for extra in all_matchings(residual, edges):
        ms = base.copy()
        for j in members(extra):
            for i in cells[j]:
                ms[i] |= 1 << j
        check(ms[0] == start and tuple(ms[1:]) in direct)
        lifted[ms[-1]] = ms
    check(set(lifted) == {n for m, n in direct})
    best = max(map(int.bit_count, lifted))
    check(best == base[-1].bit_count() + len(nx.max_weight_matching(residual, maxcardinality=True)))
    print("centre", last_centre, "histories", len(direct), "final matchings", len(lifted),
          "best final rank", len(g)-2*best)
    return {(m, n) for m, n in direct if 2*n.bit_count() == len(g)}


def diagram(g, fields, links, pin=False, blocks=()):
    """Compare binary cuts with exhaustive histories at every terminal matching."""
    edges, req, rows = prepare(g, fields)
    if pin:
        rows[0] = [req[0]]
    # Node masks represent a part of the diagram, one part per spatial edge.
    count = len(fields)

    def cut_price(a):
        edits = sum(w for i, j, w in links if (a >> i ^ a >> j) & 1)
        return edits + sum(price for group, price in blocks
                           if len({a >> i & 1 for i in group}) == 2)

    def optimal(j, last):
        yes, no = 0, 0
        for i, allowed in enumerate(rows):
            if all(m >> j & 1 for m in allowed):
                yes |= 1 << i
            if all(not (m >> j & 1) for m in allowed):
                no |= 1 << i
        if last is not None:
            if last:
                yes |= 1 << (count-1)
            else:
                no |= 1 << (count-1)
        if yes & no:
            return None
        return min((cut_price(s), s.bit_count(), s) for s in range(1 << count)
                   if s & yes == yes and not s & no)

    prices = [[optimal(j, b) for j in range(len(edges))] for b in (0, 1, None)]

    def recover(t):
        result = [0] * count
        paid = 0
        for j in range(len(edges)):
            cell = prices[2 if t is None else t >> j & 1][j]
            check(cell is not None)
            cost, _, bits = cell
            paid += cost
            for i in members(bits):
                result[i] |= 1 << j
        check(all(m in row for m, row in zip(result, rows, strict=True)))
        check(t is None or t == result[-1])
        check(paid == total(result))
        return paid

    def total(ms):
        value = sum(w * (ms[i] ^ ms[j]).bit_count() for i, j, w in links)
        for group, price in blocks:
            touched = 0
            for i, j in combinations(group, 2):
                touched |= ms[i] ^ ms[j]
            value += price * touched.bit_count()
        return value

    direct = {}
    for ms in product(*rows):
        cost = total(ms)
        direct[ms[-1]] = min(cost, direct.get(ms[-1], cost))
    check({t: recover(t) for t in rows[-1]} == direct)
    check(recover(None) == min(direct.values()))
    terminal = sorted(c for m, c in direct.items() if 2*m.bit_count() == len(g))
    answer = len(direct), min(direct.values()), terminal
    print("diagram", len(g), answer)
    return answer


def diagram_controls():
    # The same link prices apply to every edge. The first matching is
    # prescribed. The two diagrams have a branch, a join and a cross-link.
    links = [(0, 1, 1), (0, 2, 2), (0, 3, 1), (1, 4, 1), (2, 4, 3), (3, 4, 1), (1, 2, 2)]
    check(diagram(nx.dodecahedral_graph(), [824982, 634006, 694994, 608950, 832722],
                  links, True) == (25, 95, [114]))
    check(diagram(nx.cubical_graph(), [54, 85, 165, 99, 165], links, True)
          == (108, 40, [40, 44, 44, 46, 46, 48, 50, 50, 52]))

    # Repeated changes of an edge within one block count only once.
    # The direct test forms unions of actual symmetric differences.
    blocks = [((0, 1, 2, 4), 2), ((1, 2, 3), 3), ((2, 3, 4), 5)]
    check(diagram(nx.cubical_graph(), [54, 85, 165, 99, 165], links, True, blocks)
          == (108, 100, [104, 112, 112, 120, 122, 122, 130, 130, 140]))
    fields = [824982, 634006, 694994, 608950, 832722]
    check(diagram(nx.dodecahedral_graph(), fields, links, True, blocks) == (25, 232, [277]))
    check(diagram(nx.dodecahedral_graph(), fields, [], True, [(tuple(range(5)), 1)])
          == (25, 18, [20]))

    # Two opposite forced choices. Maximizing the selected set for
    # both binary cuts would overlap at all three intermediate nodes.
    parallel = [(i, j, 1) for i in (0, 4) for j in (1, 2, 3)]
    check(diagram(nx.path_graph(3), [4, 2, 2, 2, 1], parallel) == (1, 6, []))

    # Different link prices for each spatial edge break the theorem.
    # On a single two-link path, both edges prefer the middle node.
    costs = [(3*(1-a) + a, (1-b)*3 + b) for a, b in product((0, 1), repeat=2)]
    check(sum(map(min, zip(*costs))) == 2)
    check(min(map(sum, costs[:3])) == 4)


if __name__ == "__main__":
    prism()
    loop([824982, 634006, 694994, 608950], (0, 36, 38))
    loop([701606, 861366, 701610, 694950], (2, 30, 30))
    check(regional(13) == {(688005665, 709435937)})
    check(not regional(9))
    diagram_controls()
