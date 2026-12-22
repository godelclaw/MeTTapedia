"""Measure the number of partner changes before a mark can move.

Every graph node is a whole perfect matching. Join two nodes when the
matchings share precisely one edge. Search at a fixed mark before
allowing a pivot to the other arc of a face. Includes terminal partners.

The seed is the plantri-derived triangulation from local_clock.py.
The two outputs are finite graph controls, separate from proof streams.
"""

from collections import Counter, defaultdict
from itertools import chain, pairwise
from pathlib import Path
import re

import networkx as nx

from augment import check, edge, geometry, perfect, remainder, short_separators
from local_clock import UPPER


def dual(rows):
    source = nx.Graph((i, j) for i, row in enumerate(rows) for j in row)
    plane, emb = nx.check_planarity(source)
    check(plane)
    emb.check_structure()
    seen, index = set(), {}
    for arc in emb.edges:
        if arc in seen:
            continue
        face = tuple(emb.traverse_face(*arc, seen))
        check(len(face) == 3)
        for dart in pairwise(face + face[:1]):
            index[dart] = tuple(sorted(face))
    g = nx.Graph((index[x, y], index[y, x]) for x, y in source.edges)
    return nx.convert_node_labels_to_integers(g, ordering="sorted")


def exchange(g):
    labels = sorted(edge(i, j) for i, j in g.edges)
    bit = {e: 1 << i for i, e in enumerate(labels)}
    full = [frozenset(m) for m in perfect(g, set(g))]
    masks = {sum(bit[e] for e in m): m for m in full}
    check(len(masks) == len(full))
    nodes = sorted(masks)
    by_mark, sites = defaultdict(nx.Graph), defaultdict(set)
    for i, f in enumerate(nodes):
        for h in nodes[:i]:
            both = f & h
            if both.bit_count() != 1:
                continue
            e = labels[both.bit_length() - 1]
            check(masks[f] & masks[h] == {e})
            by_mark[e].add_edge(f, h)
            sites[f].add(e)
            sites[h].add(e)

    # Independently test the component classification against the graph
    # of actual pairs. Every complementary cycle is included.
    terminal = set()
    for f in nodes:
        m = masks[f]
        check(nx.is_perfect_matching(g, m))
        odd = [c for c in nx.connected_components(remainder(g, m)) if len(c) % 2]
        if not odd:
            terminal.add(f)
            continue
        links = set()
        if len(odd) == 2:
            links = {e for e in m if all(set(e) & c for c in odd)}
        check(links == sites[f])
    return masks, by_mark, sites, terminal


def distances(g, rows):
    masks, by_mark, sites, terminal = rows
    counts, records = Counter(), []
    d = geometry(g)
    for v in d:
        boundary = {d[v][j]['primal'] for j in d[v]}
        n = len(boundary)
        for e in boundary:
            links = by_mark[e]
            # x and y belong to the same complementary cycle precisely
            # when all complementary cycles are even, given a partner.
            x, y = e
            for f in links:
                check((f in terminal) == nx.has_path(remainder(g, masks[f]), x, y))
            arc = boundary - {e}
            targets = [f for f in links if f in terminal or sites[f] & arc]
            dist = nx.multi_source_dijkstra_path_length(links, targets) if targets else {}
            for f in links:
                steps = dist.get(f, -1)
                counts[n, steps] += 1
                if steps == 2:
                    check(f not in terminal and not sites[f] & arc)
                    check(all(h not in terminal and not sites[h] & arc for h in links[f]))
                    h, k = next((h, k) for h in links[f] for k in links[h] if k in targets)
                    check(masks[f] & masks[h] == masks[h] & masks[k] == {e})
                    records.append((e, f, h, k, k in terminal, sites[k] & arc))
    return counts, records


def nonagon():
    edges = {edge(i, j) for i, row in enumerate(UPPER) for j in row}
    for old, new in [((15, 23), (14, 24)), ((14, 23), (22, 24)), ((14, 22), (13, 24))]:
        a, b = old
        c, d = new
        check(old in edges and new not in edges)
        check(all(edge(i, j) in edges for i in (a, b) for j in (c, d)))
        edges.remove(old)
        edges.add(new)
    return dual(tuple(sorted(j for i, j in edges if i == x) for x in range(len(UPPER))))


def barrier(g, data):
    """Check all exits, including both phases at the alternate mark."""
    masks, by_mark, sites, terminal = data
    d = geometry(g)
    v, = [v for v in d if d.degree(v) == 9]
    e = (37, 38)
    w, = [w for w in d[v] if d[v][w]["primal"] == e]
    check(d.degree(w) == 5)
    arc = {d[v][j]["primal"] for j in d[v]} - {e}
    side = {d[w][j]["primal"] for j in d[w]} - {e}
    links = by_mark[e]
    orbit, = [c for c in nx.connected_components(links)
              if not any(f in terminal or sites[f] & arc for f in c)]
    check(len(orbit) == 6 and all(links.degree(f) == 2 for f in orbit))
    order = [min(orbit)]
    for _ in range(5):
        order.append(min(set(links[order[-1]]) - set(order)))
    exits = []
    for i, f in enumerate(order):
        check(set(links[f]) == {order[i-1], order[(i+1) % 6]})
        curves = list(nx.connected_components(remainder(g, masks[f])))
        check(len(curves) == 3 and sum(len(c) % 2 for c in curves) == 2)
        alternate, = sites[f] & side
        check(alternate == (15, 18 if i % 2 == 0 else 16))
        escapes = set(by_mark[alternate][f])
        check(len(escapes) == 2 and escapes <= terminal)
        for h in escapes:
            check(masks[h] & masks[f] == {alternate})
            check(nx.is_bipartite(remainder(g, masks[h])))
        exits.append(min(escapes))
    return order, exits


def contacts(g, data):
    """Check both ways of choosing a face at each short contact.

    A node is a whole matching. A transition may use any mark in the
    permitted boundary. Record distances only from matchings which can
    actually be paired at the contact edge.
    """
    _, by_mark, sites, terminal = data
    dual = geometry(g)
    rims = {i: {dual[i][v]['primal'] for v in dual[i]} for i in dual}
    pentagons = [i for i in dual if len(rims[i]) == 5]
    good = [i for i in pentagons if any(len(rims[v]) == 5 for v in dual[i])
            or sum(len(rims[v]) == 6 for v in dual[i]) >= 3]
    check(len(good) >= 12)
    lengths = [Counter(), Counter()]
    classes = Counter()
    for i in pentagons:
        for j in dual[i]:
            if len(rims[j]) > 6:
                continue
            e = dual[i][j]['primal']
            check(rims[i] & rims[j] == {e})
            links = by_mark[e]
            # Neither endpoint finishes within one step at this same mark.
            blocked = {f for f in links if f not in terminal and not terminal.intersection(links[f])}
            for f, h in links.edges:
                if f in blocked and h in blocked:
                    marks = [(sites[u] & rims[v]) - {e} for u in (f, h) for v in (i, j)]
                    check(all(marks) and len(set.union(*marks)) == 4)
                    classes[len(rims[j])] += 1
            for record, allowed in zip(lengths, (rims[i], rims[i] | rims[j])):
                moves = nx.Graph()
                for a in allowed:
                    moves.add_edges_from(by_mark[a].edges)
                targets = terminal.intersection(moves)
                dist = nx.multi_source_dijkstra_path_length(moves, targets) if targets else {}
                record.update(dist.get(f, -1) for f in links)
    print("qualified pentagons, pairs requiring four choices", len(good), sorted(classes.items()))
    print("finish distances (pentagon, union)", [sorted(row.items()) for row in lengths])
    return lengths


def replay(g, total):
    check(len(g) == 52)
    check(set(short_separators(g, geometry(g))) == {(5, (5, 47))})
    data = exchange(g)
    check((len(data[0]), len(data[3]), sum(r.size() for r in data[1].values())) == total)
    small, large = contacts(g, data)
    check(-1 not in small and -1 not in large)
    counts, records = distances(g, data)
    print("full, even, pairs", *total)
    print("face size, distance (-1 is unreachable), count", sorted(counts.items()))
    return data, counts, records


def packed(values, bits=2):
    """Little-endian fields, one per vertex."""
    values = list(values)
    check(all(0 <= v < (1 << bits) for v in values))
    return sum(v << (bits * i) for i, v in enumerate(values))


def encode(g, data, order, exits):
    """Regenerate the short Lean input. No solver traces are needed."""
    cells = range(len(g))
    slots = [sorted(g[i]) for i in cells]

    def matching(edges):
        mate = {a: b for e in edges for a, b in (e, e[::-1])}
        return packed(slots[i].index(mate[i]) for i in cells)

    def visit(h, root):
        return nx.single_source_shortest_path_length(h, root)

    masks = data[0]
    columns = [packed((row[j] for row in slots), 6) for j in range(3)]
    rows = []
    for f, h in zip(order, exits):
        m = masks[f]
        off = remainder(g, m)
        label, depth, parent = {}, {}, {}
        spare = next(c for c in nx.connected_components(off) if not c & {37, 38})
        z = min(spare)
        for tag, root in enumerate([37, 38, z]):
            dist = visit(off, root)
            for i, d in dist.items():
                label[i], depth[i] = tag, d
                parent[i] = 0 if not d else slots[i].index(min(
                    j for j in off[i] if dist[j] < d))
        check(set(depth) == set(cells))
        even = remainder(g, masks[h])
        # Alternate on each even cycle starting on its smaller arm.
        colour = set()
        for comp in nx.connected_components(even):
            root = min(comp)
            i, j = root, min(even[root])
            while True:
                colour.add(edge(i, j))
                k, = set(even[j]) - {i}
                if k == root:
                    break
                i, j = k, (set(even[k]) - {j}).pop()
        rest = {edge(i, j) for i, j in even.edges} - colour
        check(all(nx.is_perfect_matching(g, v) for v in (colour, rest)))
        rows.append((matching(m), z, packed(label[i] for i in cells),
                     packed((depth[i] for i in cells), 6), packed(parent[i] for i in cells),
                     matching(masks[h]), matching(colour), matching(rest)))
    return columns, list(zip(*rows))


def rotation_fields(g, arcs):
    """Orient the first arc and label all darts by face."""
    plane, emb = nx.check_planarity(g)
    check(plane)
    slots = [sorted(g[i]) for i in range(len(g))]
    rev = tuple(emb.traverse_face(*arcs[0][:2])) != arcs[0]
    signs, labels, backs = [], {}, {}
    for i, row in enumerate(slots):
        nxt = emb.next_face_half_edge(row[0], i)[1]
        step = row.index(nxt)
        check(step in (1, 2))
        signs.append((step == 2) != rev)
        for t, j in enumerate(row):
            backs[i, t] = slots[j].index(i)
    for i, row in enumerate(slots):
        for t in range(3):
            if (i, t) in labels:
                continue
            tag = len(set(labels.values()))
            j, a = i, t
            while (j, a) not in labels:
                labels[j, a] = tag
                k = slots[j][a]
                a = (backs[j, a] + 1 + signs[k]) % 3
                j = k
            check((j, a) == (i, t))
    check(len(labels) == 156 and len(set(labels.values())) == 28)
    order = range(len(g))
    height = nx.single_source_shortest_path_length(g, 0)
    fields = [packed(signs, 1), packed((height[i] for i in order), 4)]
    fields += [packed((backs[i, t] for i in order)) for t in range(3)]
    fields += [packed((labels[i, t] for i in order), 5) for t in range(3)]
    for arc in arcs:
        ports = [slots[i].index(j) for i, j in pairwise(arc + arc[:1])]
        check(len({labels[i, t] for i, t in zip(arc, ports)}) == 1)
        fields.append(packed(ports))
    return fields


def rotation_code(g):
    return rotation_fields(g, ((37, 34, 36, 48, 49, 40, 24, 22, 38),
                               (37, 38, 18, 15, 16)))


def compare_lean(stem, values):
    """Check all packed fields against the proof inputs, in declaration order."""
    directory = Path(__file__).resolve().parents[4] / "lean/fourcolor-classical/MettapediaFourColor"
    source = (directory / (stem + ".lean")).read_text(encoding="utf-8")
    fields = [int(x, 16) for x in re.findall(r"\b0x[0-9a-fA-F]+\b", source)]
    check(fields == list(values))
    print(stem, len(fields), "packed fields agree")


if __name__ == "__main__":
    _, counts, records = replay(dual(UPPER), (2958, 1128, 16716))
    check(max(d for n, d in counts if n == 8) == 2 and counts[8, 2] == 2)
    check(sorted(r[4] for r in records) == [False, True])
    n = nonagon()
    data, counts, _ = replay(n, (2538, 960, 12733))
    check(counts[9, -1] == 6 and counts[9, 4] == 1)
    order, exits = barrier(n, data)
    print("closed cycle", order)
    print("one terminal choice at the other face for each state", exits)
    columns, rows = encode(n, data, order, exits)
    compare_lean("LocalNonagon", chain(columns, *rows))
    compare_lean("LocalNonagonMap", rotation_code(n))
