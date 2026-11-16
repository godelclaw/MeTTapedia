#!/usr/bin/env python3
"""Replay actual five-cycle cuts on fixed native cylinder and residual fixtures."""
from collections import defaultdict
from itertools import combinations
import json
import networkx as nx

from check_arbitrary_cap_band import assemble, wheel
from check_thin_cap_palette_obstruction import models


def read_cut(model, row):
    graph = model['graph']
    assert len(row) == len(set(row)) == 5
    assert set(dict(graph.degree()).values()) <= {5, 6}
    cycle_edges = {frozenset((row[i], row[(i+1) % 5])) for i in range(5)}
    assert {frozenset(e) for e in graph.subgraph(row).edges()} == cycle_edges
    incident = defaultdict(list)
    for index, triangle in enumerate(model['triangles']):
        for edge in combinations(triangle, 2):
            incident[frozenset(edge)].append(index)
    assert all(len(faces) == 2 for faces in incident.values())
    dual = nx.Graph()
    dual.add_nodes_from(range(len(model['triangles'])))
    dual.add_edges_from(incident.values())
    assert dual.number_of_edges() == graph.number_of_edges()
    assert nx.is_connected(dual) and set(dict(dual.degree()).values()) == {3}
    cut = [tuple(incident[edge]) for edge in cycle_edges]
    assert len(cut) == 5 and len({v for edge in cut for v in edge}) == 10
    opened = dual.copy()
    opened.remove_edges_from(cut)
    shores = sorted(nx.connected_components(opened), key=lambda s: (len(s), min(s)))
    assert len(shores) == 2
    assert all(len(shore) >= 5 and len(shore) % 2 == 1 for shore in shores)
    around = defaultdict(set)
    for index, triangle in enumerate(model['triangles']):
        for v in triangle:
            around[v].add(index)
    triangle_index = {frozenset(triangle): i for i, triangle in enumerate(model['triangles'])}
    side = shores[0]
    touched = {v for v in graph if around[v] & side and around[v] - side}
    assert touched == set(row)
    for v in touched:
        star = model['rings'][v]
        faces = [triangle_index[frozenset((v, star[i], star[(i+1) % len(star)]))]
                 for i in range(len(star))]
        assert set(faces) == around[v]
        changes = sum((faces[i] in side) != (faces[(i+1) % len(faces)] in side)
                      for i in range(len(faces)))
        assert changes == 2
    fillings = set.intersection(*(set(graph[v]) for v in row))
    fillings = {v for v in fillings if graph.degree(v) == 5}
    pure_counts = []
    for shore in shores:
        pure = {v for v in graph if around[v] <= shore}
        pure_counts.append(len(pure))
        assert len(shore) - opened.subgraph(shore).number_of_edges() + len(pure) == 1
        if len(shore) == 5:
            assert len(pure) == 1
            assert pure <= fillings
        if not fillings:
            assert len(shore) >= 7
    budget = sum(graph.degree(v)-2 for v in touched)
    assert budget <= 20
    return dict(source_vertices=len(graph), source_faces=dual.number_of_nodes(),
                exact_cut_edges=5, distinct_cut_endpoints=10,
                connected_shore_vertices=[len(s) for s in shores],
                whole_faces_on_shores=pure_counts, degree_five_fillings=len(fillings),
                actual_transition_faces=len(touched), transitions_per_face=2,
                remaining_face_occurrences=budget)


def main():
    checks = []
    for height, row_index, twist in [(1, 0, 0), (2, 1, 2), (5, 2, 4)]:
        model = assemble(wheel(5), wheel(5), height, twist)
        row = [('row', row_index, i) for i in range(5)]
        record = read_cut(model, row)
        record['fixture'] = dict(kind='capped cylinder', bands=height, row=row_index, twist=twist)
        assert bool(record['degree_five_fillings']) == (height == 1)
        checks.append(record)
    residual, _, _, _, _ = models()
    centre = next(v for v in sorted(residual['graph']) if residual['graph'].degree(v) == 5)
    row = residual['rings'][centre]
    record = read_cut(residual, row)
    assert record['source_vertices'] == 4327 and record['degree_five_fillings'] >= 1
    record['fixture'] = dict(kind='preserved thin-band residual', selected_degree_five_star=centre)
    checks.append(record)
    print(json.dumps(dict(status='fixed native five-cycle cut replays passed', cases=checks,
                         scope='Program checks of actual edges, rotations and shores. Generic cut/filling/budget theorems are separately Lean-proved. No universal cylinder recognition, source colouring or residual census is inferred.'), indent=2))


if __name__ == '__main__':
    main()
