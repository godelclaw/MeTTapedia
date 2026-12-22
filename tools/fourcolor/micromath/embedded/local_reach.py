"""Small uncompressed controls for the matching reconfiguration proofs.

Every node stores the matching and the whole sign field, modulo global
reversal. Buffered vertices also store the largest matching size seen.
Thresholds count changed undirected edges or use the least common ball.
"""

from collections import defaultdict, deque
from functools import lru_cache
from itertools import combinations, product

import networkx as nx

from augment import check, edge, geometry, short_separators


def members(mask):
    while mask:
        yield (mask & -mask).bit_length() - 1
        mask &= mask - 1


def all_matchings(g, edges):
    """Branch at the first available vertex, before testing any signs."""
    def visit(free, m):
        if not free:
            yield m
            return
        i = min(free)
        rest = free - {i}
        yield from visit(rest, m)
        for j in g[i]:
            if j in rest:
                yield from visit(rest - {j}, m | (1 << edges.index(edge(i, j))))
    yield from visit(set(g), 0)


def signs(g, edges, matching):
    """Bipartition every remainder component, retaining all relative phases."""
    rem = [[] for _ in g]
    for k, (x, y) in enumerate(edges):
        if not matching >> k & 1:
            rem[x].append(y)
            rem[y].append(x)
    colour = {}
    pieces = []
    for i in range(len(g)):
        if i in colour:
            continue
        colour[i] = 0
        q = [i]
        for j in q:
            for t in rem[j]:
                if t not in colour:
                    q.append(t)
                    colour[t] = 1 - colour[j]
                elif colour[t] == colour[j]:
                    return
        pieces.append(sum(1 << x for x in q))
    rows = [sum(v << i for i, v in colour.items())]
    for part in pieces[1:]:
        rows += [x ^ part for x in rows]
    yield from rows


def compulsory(edges, p):
    return sum(1 << i for i, (x, y) in enumerate(edges)
               if ((p >> x) ^ (p >> y)) & 1 == 0)


def clash(edges, a, b):
    """Only edges meeting a *different* compulsory edge of the other field."""
    def endpoints(m):
        return {x for i in members(m) for x in edges[i]}

    def reject(m, busy):
        return sum(1 << i for i in members(m) if not busy.isdisjoint(edges[i]))

    return reject(a, endpoints(b & ~a)) | reject(b, endpoints(a & ~b))


def exposure(g, edges, p, masks):
    """Check all simultaneous requests on the loose vertices."""
    fixed = compulsory(edges, p)
    loose = set(g) - {v for i in members(fixed) for v in edges[i]}
    best = max(map(int.bit_count, masks))
    opts = [m for m in masks if m.bit_count() == best]
    holes = [set(g) - {v for i in members(m) for v in edges[i]} for m in opts]
    d = len(g) - 2*best
    core = set.union(*holes)
    all_sets = [set(a) for i in range(len(loose)+1) for a in combinations(loose, i)]
    neighbours = {x: set(g[x]) & loose for x in loose}

    def margin(a):
        return len(set().union(*(neighbours[x] for x in a))) + d - len(a)

    slack = [(a, margin(a)) for a in all_sets if a <= core]
    check(margin(core) == 0 and all(r > 0 or a == core for a, r in slack))
    for req in all_sets:
        yes = any(req <= h for h in holes)
        test = req <= core and all(r >= len(req) for a, r in slack if a.isdisjoint(req))
        check(test == yes)
        if d == len(req) == 2:
            check(yes == (req <= core and len({p >> i & 1 for i in req}) == 2))
    return any(not any({i, j} <= h for h in holes) for i, j in combinations(core, 2))


def comparison(edges, p, q, rows):
    """Intersect all actual XOR supports, and check simultaneous attainment."""
    a, b = compulsory(edges, p), compulsory(edges, q)
    diff = clash(edges, a, b)
    least = (1 << len(edges)) - 1
    attained = set()
    for m, n in product(rows[p], rows[q]):
        least &= m ^ n
        if m ^ n == diff:
            attained.add((m.bit_count(), n.bit_count()))
    check(least == diff and attained)
    # Optional edges on the common loose set have to be jointly attainable.
    left = {m & ~a for m in rows[p]}
    right = {n & ~b for n in rows[q]}
    cap = max(map(int.bit_count, left & right))
    old, new = max(map(int.bit_count, left)), max(map(int.bit_count, right))
    gain = (b & ~a).bit_count() - (a & ~b).bit_count() - (old-cap) + (new-cap)
    check(gain == max(map(int.bit_count, rows[q])) - max(map(int.bit_count, rows[p])))
    # Among switches with this exact support, the same witnesses
    # maximize both matching sizes. Requiring one more edge on either
    # side must fail, even if the other size is left unconstrained.
    padded = ((a | (b & ~diff)).bit_count() + cap,
              (b | (a & ~diff)).bit_count() + cap)
    check(padded in attained)
    check(all(i <= padded[0] and j <= padded[1] for i, j in attained))
    return diff, min(padded)


def buffered_fields(best, target, switches, test, spare):
    """Reverse paths through optimal sign fields. Values count matched pairs."""
    incoming = defaultdict(list)
    for (p, q), (delta, floor) in switches.items():
        if test(delta):
            for src, dst in ((p, q), (q, p)):
                if best[src] <= best[dst] and best[src] <= floor + spare:
                    incoming[dst].append(src)
    ready = {p for p, n in best.items() if n == target}
    todo = list(ready)
    for q in todo:
        for p in incoming[q]:
            if p not in ready:
                ready.add(p)
                todo.append(p)
    return ready


def regional_costs(edges, rows, switches, balls):
    """Compare common exteriors with the full graph of actual witness pairs.

    All scores here count matching edges, so a larger value means a lower
    rank. Keep one exterior fixed before maximizing the interior on each side.
    """
    full = (1 << len(edges)) - 1
    incident = [sum(1 << j for j, f in enumerate(edges) if set(e) & set(f))
                for e in edges]

    @lru_cache(None)
    def busy(mask):
        if not mask:
            return 0
        return incident[(mask & -mask).bit_length() - 1] | busy(mask & (mask - 1))

    @lru_cache(None)
    def maximum(mask):
        if not mask:
            return 0
        first = (mask & -mask).bit_length() - 1
        return max(maximum(mask & (mask - 1)),
                   (1 << first) | maximum(mask & ~incident[first]), key=int.bit_count)

    def matchings(mask):
        if not mask:
            yield 0
            return
        first = (mask & -mask).bit_length() - 1
        yield from matchings(mask & (mask - 1))
        for m in matchings(mask & ~incident[first]):
            yield m | (1 << first)

    def complete(req, outer, region):
        return req | outer | maximum(region & ~busy(req | outer))

    @lru_cache(None)
    def ends(mask):
        return sum(1 << v for v in {v for i in members(mask) for v in edges[i]})

    @lru_cache(None)
    def avoiding(vertices):
        return sum(1 << i for i in range(len(edges)) if not ends(1 << i) & vertices)

    def reservations(ports, region, a, b):
        fixed = (a | b) & ~region
        # Compulsory interior edges already reserve their endpoints.
        required = ports & ends((a | b) & region)
        flexible = ports & ~ends(a | b)
        mask = flexible
        while True:
            free = full & ~region & ~busy(fixed) & avoiding(mask | required)
            yield fixed | maximum(free)
            if not mask:
                break
            mask = (mask - 1) & flexible

    incompatible = 0
    witnesses = profiles = saved = 0
    costs = {}
    for (p, q), (delta, narrow) in switches.items():
        a, b = compulsory(edges, p), compulsory(edges, q)
        for region in balls:
            if delta & ~region:
                continue
            fixed = (a | b) & ~region
            ports = ends(region) & ends(full & ~region)
            # Store a shared witness before either side fills its interior.
            table = {}
            for extra in matchings(full & ~region & ~busy(a | b)):
                w = fixed | extra
                key = ports & ~ends(w)
                witnesses += 1
                if key not in table or w.bit_count() > table[key].bit_count():
                    table[key] = w
            profiles += len(table)
            reserved = set(reservations(ports, region, a, b))
            saved += len(reserved)
            scores = set()
            for w in reserved:
                m, n = complete(a, w, region), complete(b, w, region)
                check(m in rows[p] and n in rows[q] and m & ~region == n & ~region == w)
                scores.add((m.bit_count(), n.bit_count()))
            score = max(min(pair) for pair in scores)
            for w in table.values():
                i = complete(a, w, region).bit_count()
                j = complete(b, w, region).bit_count()
                check(any(x >= i and y >= j for x, y in scores))
            # Direct comparison uses every matching and checks frozen edges
            # by identity, with no compulsory-edge or capacity shortcut.
            actual = {(m.bit_count(), n.bit_count()) for m in rows[p] for n in rows[q]
                      if not (m ^ n) & ~region}
            check(scores <= actual)
            check(all(any(x >= i and y >= j for x, y in scores) for i, j in actual))
            check(score >= narrow)
            separate = tuple(map(max, zip(*scores)))
            incompatible += separate not in scores
            costs[p, q] = (delta, max(score, costs.get((p, q), (0, 0))[1]))
    better = sum(k > switches[pair][1] for pair, (_, k) in costs.items())
    print(witnesses, "exterior choices reduced to", profiles, "occupied-port patterns")
    print(saved, "distinct shared witnesses after maximizing with reserved ports")
    return costs, better, incompatible


def frozen_path():
    """The middle edge of an eight-vertex path cannot serve both optima."""
    g = nx.path_graph(8)
    edges = [(i, i + 1) for i in range(7)]
    p, q = (int(s[::-1], 2) for s in ("01010101", "01101001"))
    rows = {p: [], q: []}
    for m in all_matchings(g, edges):
        for field in signs(g, edges, m):
            if field in rows:
                rows[field].append(m)
    middle = 1 << 3
    region = ((1 << len(edges)) - 1) ^ middle
    switch = comparison(edges, p, q, rows)
    costs, _, incompatible = regional_costs(edges, rows, {(p, q): switch}, [region])
    check(incompatible == 1 and costs[p, q][1] == 3)
    # With the middle edge forbidden we get (4,2). With it required
    # we get (3,3). Combining the two marginal maxima invents (4,3).
    def sizes(used):
        return tuple(max(m.bit_count() for m in rows[field] if bool(m & middle) == used)
                     for field in (p, q))
    check((sizes(False), sizes(True)) == ((4, 2), (3, 3)))
    print("Path control rejected the incompatible pair (4, 3)")


def reachable(adj, sizes, target, spare):
    """Reverse BFS on actual states, with an explicit record for each path.

    'strict' forbids ties. Integer s permits s lost pairs from the record.
    Taking s=target imposes no rank constraint.
    """
    goal = {i for i, n in enumerate(sizes) if n == target}
    reached = {(i, target) for i in goal}
    queue = deque(reached)
    while queue:
        j, record = queue.popleft()
        for i in adj[j]:
            if spare == "strict":
                if sizes[i] >= sizes[j]:
                    continue
                prev = (sizes[i],)
            elif sizes[j] == record:
                prev = range(sizes[i], min(record, sizes[i]+spare)+1)
            else:
                prev = (record,) if sizes[i] <= record <= sizes[i]+spare else ()
            for a in prev:
                check(record == max(a, sizes[j]))
                if (i, a) not in reached:
                    reached.add((i, a))
                    queue.append((i, a))
    return {i for i, n in enumerate(sizes) if (i, n) in reached}


def layered(adj, sizes, target, spare):
    """Alternative record elimination. Close one interval before descending."""
    layers = defaultdict(set)
    for i, n in enumerate(sizes):
        layers[n].add(i)
    good = set(layers[target])
    for n in sorted(layers, reverse=True)[1:]:
        low = n if spare == "strict" else n-spare
        ready = {i for j in good for i in adj[j] if low <= sizes[i] <= n}
        if spare != "strict":
            todo = list(ready)
            for i in todo:
                for j in adj[i]:
                    if low <= sizes[j] <= n and j not in ready:
                        ready.add(j)
                        todo.append(j)
        good.update(ready & layers[n])
    return good


def components(fields, rows, target, links, test):
    graph = defaultdict(list)
    for (p, q), diff in links.items():
        if test(diff):
            graph[p].append(q)
            graph[q].append(p)
    ready = {p for p in fields if any(m.bit_count() == target for m in rows[p])}
    todo = list(ready)
    for p in todo:
        for q in graph[p]:
            if q not in ready:
                ready.add(q)
                todo.append(q)
    return ready


def replay():
    g = nx.dodecahedral_graph()
    check(set(short_separators(g, geometry(g))) == {(5, (5, 15))})
    edges = sorted(edge(*e) for e in g.edges())
    rows = defaultdict(list)
    for m in all_matchings(g, edges):
        for p in signs(g, edges, m):
            rows[p].append(m)
    vertices = [(p, m) for p in rows for m in rows[p]]
    target = len(g)//2
    sizes = [m.bit_count() for p, m in vertices]
    minimum = min(compulsory(edges, p).bit_count() for p in rows)
    peaks = {i for i, (p, m) in enumerate(vertices)
             if m == compulsory(edges, p) and sizes[i] == minimum}
    check((len(rows), len(vertices), len(set(m for p, m in vertices)), len(peaks))
          == (125, 2155, 2095, 125))
    blocked = [p for p in rows if exposure(g, edges, p, rows[p])]
    check(blocked)
    switches = {(p, q): comparison(edges, p, q, rows) for p, q in combinations(rows, 2)}
    links = {pair: delta for pair, (delta, _) in switches.items()}
    best = {p: max(map(int.bit_count, masks)) for p, masks in rows.items()}
    print("125 fields, 2155 full states, 2095 matchings, 125 maximum-cut starts")
    print(len(blocked), "fields with incompatible individual exposure requests")
    print(len(links), "field pairs with simultaneous best ranks at minimum support")
    dist = dict(nx.all_pairs_shortest_path_length(g))
    balls = {r: {sum(1 << i for i, (u, v) in enumerate(edges)
                     if max(d[u], d[v]) <= r) for d in dist.values()} for r in (1, 2, 3)}
    regional, better, incompatible = regional_costs(edges, rows, switches, balls[2])
    check((len(regional), better, incompatible) == (1180, 660, 0))
    print(len(regional), "radius-two pairs,", better, "improved by additional interior edits")
    policies = ("strict", 0, 1, 2, target)
    first = {}
    for metric, tests in (("edits", range(1, 8)), ("radius", range(1, 4))):
        for k in tests:
            adj = [set() for _ in vertices]
            if metric == "edits":
                def test(delta):
                    return delta.bit_count() <= k

                for i, (_, m) in enumerate(vertices):
                    for j in range(i):
                        if test(m ^ vertices[j][1]):
                            adj[i].add(j)
                            adj[j].add(i)
            else:
                def test(delta):
                    return any(not delta & ~mask for mask in balls[k])

                for mask in balls[k]:
                    bins = defaultdict(list)
                    for i, (_, m) in enumerate(vertices):
                        bins[m & ~mask].append(i)
                    for group in bins.values():
                        for i in group:
                            adj[i].update(group)
                            adj[i].discard(i)
            route = components(rows, rows, target, links, test)
            for s in policies:
                good = reachable(adj, sizes, target, s)
                check(good == layered(adj, sizes, target, s))
                if s in (1, 2) and (metric == "radius" or k >= 2):
                    # Every field path certified by the sufficient condition
                    # must work from every legal initial matching in its field.
                    ready = buffered_fields(best, target, switches, test, s)
                    check(all(i in good for i, (p, _) in enumerate(vertices) if p in ready))
                    if s == 1 and (metric, k) in (("edits", 6), ("radius", 2)):
                        print(metric, k, "one spare pair,", len(ready), "fields certified")
                        if metric == "radius":
                            wider = buffered_fields(best, target, regional, test, s)
                            check(ready <= wider and len(ready) == 100)
                            check(len(wider) == len(rows) and len(good) == len(vertices))
                            print("Shared exterior recovers", len(wider - ready), "more fields")
                        else:
                            check(len(ready) == len(rows))
                if s == target:
                    check(good == {i for i, (p, _) in enumerate(vertices) if p in route})
                if good & peaks:
                    first.setdefault((metric, s, "best"), k)
                if peaks <= good:
                    first.setdefault((metric, s, "peak"), k)
                if len(good) == len(vertices):
                    first.setdefault((metric, s, "all"), k)
                if k == 1:
                    check(len(good & peaks) == 30)
            if all((metric, s, "all") in first for s in policies):
                break
        for s in policies:
            result = tuple(first[metric, s, tag] for tag in ("best", "peak", "all"))
            expected = (1, 6, 7 if s == "strict" else 6) if metric == "edits" else (
                1, 3 if s == "strict" else 2, 3 if s == "strict" else 2)
            check(result == expected)
            print(metric, "unrestricted" if s == target else s, result)


if __name__ == "__main__":
    frozen_path()
    replay()
