"""Two fixed spherical openings. Compare three ways to retain odd faces.

All perfect matchings are enumerated on these two graphs only. For each
first matching actually admitting a partner at the mark and having an
odd complementary loop, find the smallest number of odd intersections
after a successful exchange. Also try inclusion-minimal sides with
either face at the mark as root. No colouring test enters minimality.
"""

from collections import Counter

from augment import geometry, perfect, remainder
from four_port import Opening, RETURN, TRAPPED, chart, check, dual, edge, inputs, nx
from phase_chord import verify
from phase_overlap import ROWS, MARK, MASKS
from phase_pairs import PAIRINGS


def word(vertices):
    return sum(1 << i for i in vertices)


def regions(d, links, matching):
    h = nx.Graph()
    h.add_nodes_from(d)
    h.add_edges_from(links[e] for e in matching)
    return list(nx.connected_components(h))


def fragments(d, links, odd, common):
    """Count components of common matching edges containing oddly many odd faces."""
    parent = list(range(len(d)))
    bits = [i in odd for i in parent]
    count = len(odd)

    def root(i):
        while parent[i] != i:
            i = parent[i]
        return i

    for e in common:
        i, j = map(root, links[e])
        if i != j:
            parent[i] = j
            if bits[i] and bits[j]:
                count -= 2
            bits[j] ^= bits[i]
    return count


def grid(old, new):
    # A row or column is named by the nonempty set of odd faces in it.
    return [(s, t) for s in old for t in new if (s & t).bit_count() % 2]


def paired(cells):
    if len(cells) == 2:
        return cells[0][1] == cells[1][1]
    if len(cells) == 4:
        return any(all(cells[i][1] == cells[j][1] for i, j in pairs)
                   for pairs in PAIRINGS)
    return all(k % 2 == 0 for k in Counter(t for _, t in cells).values())


def minimal(candidates, mask):
    """Check both orientations. No priority between the two faces."""
    for invert in (0, mask):
        sides = []
        for u, m in sorted(candidates, key=lambda a: (a[0] ^ invert).bit_count()):
            v = u ^ invert
            if not any((w & v) == w for w in sides):
                sides.append(v)
                yield v, m


def restore(g, matching):
    two = remainder(g, matching)
    h = set()
    for c in nx.cycle_basis(two):
        check(len(c) % 2 == 0)
        h.update(edge(c[i], c[i+1]) for i in range(0, len(c), 2))
    check(nx.is_perfect_matching(g, h) and h.isdisjoint(matching))
    verify(g, {e: 1 if e in matching else 2 if e in h else 3
               for e in (edge(i, j) for i, j in g.edges)}, set())


def probe(rows, mark, masks):
    g = dual(rows)
    chart(g, mark, [5, 5])
    d = geometry(g)
    links = {e["primal"]: (u, v) for u, v, e in d.edges(data=True)}
    check(len(links) == g.size() and set(d) == set(range(len(d))))
    odd = {i for i in d if len(d[i]) % 2}
    mask = word(d)
    root, other = links[mark]
    tree = [(i, j, d[i][j]["primal"]) for i, j in nx.bfs_edges(d, root)]
    op = Opening(g, mark)
    f0, h0 = map(frozenset, inputs(g, masks))
    op.start(f0, h0)

    def opposite(i):
        triple = set().union(*(links[edge(i, j)] for j in g[i]))
        z, = triple - {root, other}
        return z

    x, y = mark
    z, w = opposite(x), opposite(y)
    on, off, table, labels, success, split = [], [], {}, {}, set(), set()
    for f in perfect(g, set(g)):
        m = frozenset(f)
        check(nx.is_perfect_matching(g, m) and m not in labels)
        (on if mark in m else off).append(m)
        # Integrate every difference against one reference. XOR then
        # gives the unique cut up to complement for any two matchings.
        change = m ^ f0
        side = 0
        for i, j, e in tree:
            if ((side >> i) & 1) ^ (e in change):
                side |= 1 << j
        check(change == {e for e, (i, j) in links.items() if ((side >> i) ^ (side >> j)) & 1})
        labels[m] = side
        parts = regions(d, links, m)
        table[m] = [word(s & odd) for s in parts if s & odd]
        rest = remainder(g, m)
        bad = [s for s in nx.connected_components(rest) if len(s) % 2]
        check(bool(bad) == any(len(s & odd) % 2 for s in parts))
        if not bad:
            success.add(m)
        elif mark in m and len(bad) == 2 and all(len(s & {x, y}) == 1 for s in bad):
            split.add(m)
    check(len(labels) == len(set(labels.values())))
    partners = {f: [h for h in on if f & h == {mark}] for f in on}
    check(split == {f for f in on if partners[f] and f not in success})
    check({f0, h0} <= split)
    for f in split:
        op.start(f, partners[f][0])
        for s in regions(d, links, f):
            check(len(s & odd) % 2 == ((z in s) ^ (w in s)))

    starts, costs = Counter(), {}
    for f in split:
        best, common = len(odd), len(odd)
        candidates = []
        for m in off:
            cells = grid(table[f], table[m])
            check(paired(cells) == (m in success))
            candidates.append((labels[f] ^ labels[m], m))
            if m in success:
                best = min(best, len(cells))
                common = min(common, fragments(d, links, odd, m & f))

        wins = []
        central, = [r for r in table[f] if (r >> root) & 1]
        check((central >> other) & 1 and central.bit_count() % 2 == 0)
        for v, m in minimal(candidates, mask):
            check(((v >> root) ^ (v >> other)) & 1)
            kept = links.keys() - (m | f)
            check(set().union(*kept) == set(g))
            check(any(word(s) == v for s in regions(d, links, kept)))
            cells = grid(table[f], table[m])
            if paired(cells):
                targets = [t for r, t in cells if r == central]
                relay = len(targets) == 2
                direct = relay and all((t & word([root, other])).bit_count() == 1
                                       for t in targets)
                rank = 0 if len(cells) == 2 or direct else 1 if relay else 2
                wins.append((len(cells), rank, v, m))
        check(wins)
        k, rank, _, n = min(wins)
        check(k in (2, 4) and rank <= 1)
        restore(g, n)
        costs[f] = (best, k, rank)
        starts[common, best, k] += 1
    pairs = Counter()
    for f in split:
        for h in partners[f]:
            if h in split and labels[f] < labels[h]:
                op.start(f, h)
                a, b, rank = map(min, zip(costs[f], costs[h]))
                check(rank == 0)
                pairs[a, b] += 1
    loose = sum(rank for _, _, rank in costs.values())
    print("fixed starts needing other faces in the same region", loose)
    print(len(g), "vertices,", len(labels), "matchings,", len(split), "split starts")
    print("common fragments / intersections / minimal side", sorted(starts.items()))
    print("choose either matching, unrestricted / minimal side", sorted(pairs.items()))
    return starts, pairs, loose


def replay():
    a, p, r = probe(ROWS, MARK, MASKS)
    b, q, s = probe(RETURN, (1, 3), TRAPPED)
    check((r, s) == (2, 0))
    check(sum(v for (c, _, _), v in (a+b).items() if c == 6) == 43)
    check(sum(v for (_, t, _), v in (a+b).items() if t == 4) == 4)
    check(sum(v for (_, _, k), v in (a+b).items() if k == 4) == 28)
    check(p == {(2, 2): 112, (2, 4): 5} and q == {(2, 2): 45})


if __name__ == "__main__":
    replay()
