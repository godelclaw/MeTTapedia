#!/usr/bin/env python3
"""Replay complete joint layer fields on the two preserved native sources."""
from collections import Counter, deque
from itertools import combinations, product
import json

import networkx as nx

from check_arbitrary_cap_band import assemble, wheel
from check_native_five_peeling import native, outer_boundary


PAIRS = list(combinations(range(5), 2))
BASE = {i for i, (a, b) in enumerate(PAIRS) if b-a in (1, 4)}


def kind(word):
    counts = Counter(word)
    if 0 in counts or sorted(counts.values()) != [1, 1, 3]:
        return None
    return PAIRS.index(tuple(i for i, c in enumerate(word) if counts[c] == 1))


def canonical(k):
    a, b = PAIRS[k]
    return tuple(2 if i == a else 3 if i == b else 1 for i in range(5))


def palette(source, target):
    changes = {0: 0}
    for a, b in zip(source, target):
        if a in changes and changes[a] != b:
            return None
        changes[a] = b
    if set(changes) != {0, 1, 2, 3} or len(set(changes.values())) != 4:
        return None
    return changes


def good(support):
    return BASE <= set(support) or len(support) >= 6


def key(a, b):
    return frozenset((a, b))


def normalize(field, boundary_edges):
    observed = tuple(field[e] for e in boundary_edges)
    k = kind(observed)
    if k is None:
        return None
    change = palette(observed, canonical(k))
    assert change is not None
    return k, {e: change[c] for e, c in field.items()}


def run(height, row_index, twist):
    model = assemble(wheel(5), wheel(5), height, twist)
    dual, incident, _, orders = native(model)
    source_row = [('row', row_index, i) for i in range(5)]
    opened = dual.copy()
    opened.remove_edges_from(incident[key(source_row[i], source_row[(i+1) % 5])]
                             for i in range(5))
    shores = sorted(nx.connected_components(opened), key=lambda s: (len(s), min(s)))
    traces = []

    def boundary_edges(shore):
        row = outer_boundary(shore, orders)
        return [key(v, w) for v in row for w in orders[v] if w not in shore]

    def solve(shore):
        row = outer_boundary(shore, orders)
        outgoing = boundary_edges(shore)
        assert len(outgoing) == 5
        if len(shore) == 5:
            assert len(row) == 5 and set(row) == shore
            result = {}
            for edges in product((1, 2, 3), repeat=5):
                if any(edges[i] == edges[(i-1) % 5] for i in range(5)):
                    continue
                field = {key(row[i], row[(i+1) % 5]): edges[i] for i in range(5)}
                for i, v in enumerate(row):
                    w, = [w for w in orders[v] if w not in shore]
                    field[key(v, w)] = edges[(i-1) % 5] ^ edges[i]
                normalized = normalize(field, outgoing)
                if normalized is not None:
                    result.setdefault(*normalized)
            assert set(result) == BASE
        else:
            assert len(row) == 10 and dual.subgraph(row).number_of_edges() == 10
            smaller = shore-set(row)
            inside, inner_edges = solve(smaller)
            inward_positions = [i for i, v in enumerate(row)
                                if any(w in smaller for w in orders[v])]
            assert len(inward_positions) == 5
            physical_positions = [row.index(next(v for v in e if v in row))
                                  for e in inner_edges]
            coordinates = [inward_positions.index(i) for i in physical_positions]
            assert any(coordinates == [(shift+direction*i) % 5 for i in range(5)]
                       for shift in range(5) for direction in (-1, 1))
            result = {}
            for tail in product((1, 2, 3), repeat=9):
                edges = (1,)+tail
                if any(edges[i] == edges[(i-1) % 10] for i in range(10)):
                    continue
                field = {key(row[i], row[(i+1) % 10]): edges[i] for i in range(10)}
                for i, v in enumerate(row):
                    w, = [w for w in orders[v] if w not in row]
                    field[key(v, w)] = edges[(i-1) % 10] ^ edges[i]
                required = tuple(field[e] for e in inner_edges)
                b = kind(required)
                if b not in inside:
                    continue
                change = palette(canonical(b), required)
                assert change is not None
                complete = {e: change[c] for e, c in inside[b].items()}
                assert all(e not in complete or complete[e] == c for e, c in field.items())
                complete.update(field)
                normalized = normalize(complete, outgoing)
                if normalized is not None:
                    result.setdefault(*normalized)
            assert good(result)
        for field in result.values():
            assert set(field) == {key(v, w) for v in shore for w in orders[v]}
            assert all({field[key(v, w)] for w in orders[v]} == {1, 2, 3} for v in shore)
        traces.append(dict(shore_vertices=len(shore), actual_boundary=len(row),
                           supported_types=sorted(result), complete_fields_checked=len(result)))
        return result, outgoing

    left, left_edges = solve(shores[0])
    right, right_edges = solve(shores[1])
    assert set(left_edges) == set(right_edges)
    opposite_order = [left_edges.index(e) for e in right_edges]
    assert any(opposite_order == [(shift+direction*i) % 5 for i in range(5)]
               for shift in range(5) for direction in (-1, 1))
    complete = None
    for first in left.values():
        for second in right.values():
            change = palette(tuple(second[e] for e in left_edges),
                             tuple(first[e] for e in left_edges))
            if change is not None:
                changed = {e: change[c] for e, c in second.items()}
                assert all(e not in first or first[e] == c for e, c in changed.items())
                complete = first | changed
                break
        if complete is not None:
            break
    assert complete is not None
    assert set(complete) == {key(a, b) for a, b in dual.edges()}
    assert all({complete[key(v, w)] for w in orders[v]} == {1, 2, 3} for v in dual)
    colours = {model['vertices'][0]: 0}
    queue = deque(colours)
    while queue:
        v = queue.popleft()
        for w in model['graph'][v]:
            a, b = incident[key(v, w)]
            proposed = colours[v] ^ complete[key(a, b)]
            if w in colours:
                assert colours[w] == proposed
            else:
                colours[w] = proposed
                queue.append(w)
    assert len(colours) == len(model['vertices'])
    assert all(colours[v] != colours[w] for v, w in model['graph'].edges())
    return dict(source_vertices=len(colours), dual_vertices=len(dual),
                height=height, row=row_index, twist=twist, traces=traces,
                complete_dual_field=True, every_original_edge_reconstructed=True,
                global_source_search=False)


if __name__ == '__main__':
    print(json.dumps(dict(status='complete native joint-field controls passed',
        cases=[run(*args) for args in [(2, 1, 2), (5, 2, 4)]],
        scope='Two fixed native sources; this checks the intended construction, '
              'not universal native recognition or a Lean source-colouring theorem.'), indent=2))
