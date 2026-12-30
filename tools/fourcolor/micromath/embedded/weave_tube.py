"""An unbounded two-proposal obstruction with a one-exception repair.

Indices 0..58 are the exterior. The two pentagons are 59 and 60.
Each extra block inserts rows 40..48 then 31..39 after row 31..39.
See the accompanying induction for arbitrary repetitions.
"""

from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations

from double_return import BORDER, component, fill, proper, switch
from port_surface import sphere
from readback import require


FIRST = "01201232013232310132010102320121321013232010320101323213230"
OTHER = "01202123031210301212032123030310301212123123030301201212123"
WALK = [(2, 1), (1, 22), (3, 0), (1, 1), (2, 40), (1, 13), (3, 1), (1, 2), (2, 51)]
NAMES = tuple(permutations(range(4)))


def tube():
    edges = set()

    def join(u, v):
        require(u != v, "loop")
        edges.add((min(u, v), max(u, v)))

    def ring(row):
        for i, x in enumerate(row):
            join(x, row[i-1])

    # The first ring has five sites. One advance word gives a nine-cycle.
    inner = [60, 0, 1, 2, 3]
    ring(inner)
    for x in inner:
        join(59, x)
    for k in range(6):
        outer = list(range(4 + 9*k, 13 + 9*k))
        ring(outer)
        total = 0
        advances = (1, 1, 2, 2, 3) if k == 0 else (1,)*9
        for x, run in zip(inner, advances, strict=True):
            for j in range(total, total + run + 1):
                join(x, outer[j % 9])
            total += run
        inner = outer
    for x in inner:
        join(x, 58)
    return edges


def act(edges, p, d, i, repeat=False):
    selected = component(edges, p, d, i)
    q = switch(p, d, selected)
    proper(edges, q)
    if repeat:
        # Each duplicated group meets a crossing with both ends selected.
        # Backtracking on such a crossing connects the copies of a site.
        middle = {j for j in selected if 31 <= j < 49}
        reached = {i for u, v in edges if 31 <= u < 40 <= v < 49
                   and {u, v} <= middle for i in (u, v)}
        while middle - reached:
            more = {j for e in edges if reached.intersection(e) for j in e if j in middle}
            require(more - reached, "a component could split in the repeated block")
            reached |= more
    return q


def label(p, first=0, stop=6):
    return "".join(str(p[i]) for i in range(first, stop))


def starts(edges):
    p, q = (dict(enumerate(map(int, t))) for t in (FIRST, OTHER))
    current = p
    for d, i in WALK:
        current = act(edges, current, d, i)
    require(tuple((2, 3, 1, 0)[current[i]] for i in range(59)) == tuple(q.values()),
            "one Kempe class up to names")
    out = []
    for r in (p, q):
        proper(edges, r)
        out.extend((r, act(edges, r, 2, 0, True), act(edges, r, 1, 3, True)))
    require([label(r) for r in out] ==
            ["012012", "212010", "012102", "012021", "212021", "012121"], "six words")
    require(all(not fill(r) for r in out), "unfilled rim")
    return out


def arrows(p, q, edges, start, stop):
    """Choosing p at i forces p at j when p[i] equals q[j]."""
    rows = [0]*(stop-start)
    for i, j in edges:
        if start <= i and j < stop:
            if p[i] == q[j]:
                rows[i-start] |= 1 << (j-start)
            if p[j] == q[i]:
                rows[j-start] |= 1 << (i-start)
    return rows


def closure(rows, seam=(), offset=0):
    out = [bits | (1 << i) for i, bits in enumerate(rows)]
    for i, j in seam:
        out[i+offset] |= 1 << (j+offset)
    for i in range(len(out)):
        for j in range(len(out)):
            if (out[j] >> i) & 1:
                out[j] |= out[i]
    return out


def block(rows):
    """A B A with equal column names on the two copies of A."""
    require(len(rows) == 18, "two rows")
    back = rows + [(r & 511) << 18 | (r & ~511) for r in rows[:9]]
    for i in range(9, 18):
        back[i] |= (back[i] & 511) << 18
    return back


def traces(rows):
    return {(i, j) for i in range(9) for j in range(9) if i != j and (rows[i] >> j) & 1}


def demands(p, q, x, y):
    must, avoid = set(), set()
    for c, arc in zip((x, y), BORDER, strict=True):
        must.update(i for i in arc if q[i] == c)
        avoid.update(i for i in arc if p[i] == c)
    return must, avoid


def obstructs(p, q, head, relay):
    reach = closure(head, relay, 31)
    for x, y in permutations(range(4), 2):
        must, avoid = demands(p, q, x, y)
        if not any((reach[i] >> j) & 1 for i in must for j in avoid):
            return False
    return True


def relay_for(p, q, edges):
    """Find a relation true on the cap and reproduced by one more block."""
    head = arrows(p, q, edges, 0, 40)
    if obstructs(p, q, head, set()):
        return set()
    tail = traces(closure(arrows(p, q, edges, 31, 59)))
    mid = block(arrows(p, q, edges, 31, 49))

    for n in (1, 2):
        for pairs in combinations(sorted(tail), n):
            relay = set(pairs)
            if relay <= traces(closure(mid, relay, 18)) and obstructs(p, q, head, relay):
                return relay
    raise ValueError("two implications failed")


def trials(fields, edges):
    # A joint renaming cancels. Exchanging the order inverts the relative permutation.
    for i, j in combinations_with_replacement(range(len(fields)), 2):
        for perm in NAMES:
            p, q = fields[i], {k: perm[c] for k, c in fields[j].items()}
            yield (i, j, perm), relay_for(p, q, edges)


def restore(p, q, edges):
    # The fold leaves sites 0..5 and the exceptional site with a single copy each.
    q = {i: (2, 1, 3, 0)[c] for i, c in q.items()}
    must, avoid = demands(p, q, 3, 1)
    i, c = 21, 3
    require(c not in (p[i], q[i]), "actual third choice")
    reach = closure(arrows(p, q, edges, 0, 59))
    require(any((reach[u] >> v) & 1 for u in must for v in avoid), "first conflict")
    rim = {j for e in edges if i in e for j in e if j != i}
    must.update(j for j in rim if q[j] == c)
    avoid.update(j for j in rim if p[j] == c)
    reduced = {e for e in edges if i not in e}
    reach = closure(arrows(p, q, reduced, 0, 59))
    take = {j for j in p if any((reach[u] >> j) & 1 for u in must)}
    require(not take.intersection(avoid), "second conflict")
    field = {j: p[j] if j in take else q[j] for j in p}
    field.update({i: c, 59: 3, 60: 1})
    proper(tube(), field)
    return field


def main():
    whole = tube()
    g = sphere(61, sorted(whole))
    require(g[59] == {60, *BORDER[0]} and g[60] == {59, *BORDER[1]}, "two centres")
    edges = {e for e in whole if e[1] < 59}
    fields = starts(edges)
    counts = Counter(len(r) for _, r in trials(fields, edges))
    print("Alignments by number of retained implications", sorted(counts.items()))
    require(counts == {0: 462, 1: 22, 2: 20}, "small relays")
    out = restore(fields[0], fields[3], edges)
    print("One exception", label(out, 0, 61))
    r = act(edges, fields[0], 2, 1, True)
    t = act(edges, r, 3, 2, True)
    t.update({59: 2, 60: 1})
    proper(whole, t)
    print("Two switches", label(t, 0, 61))


if __name__ == "__main__":
    main()
