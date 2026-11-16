#!/usr/bin/env python3
"""Bounded native controls for source-supplied pentacaps and wheel carriers.

These replays check literal rotations and retained edge identities on preserved
sources. They perform no colouring search and are not universal supply proofs.
The universal supply and complete reconstruction statements are Lean theorems.
"""
from collections import Counter
import json
from pathlib import Path

import networkx as nx

from check_arbitrary_cap_band import assemble, wheel
from check_native_five_peeling import native, outer_boundary
from check_boundary_release_core import sphere
from check_annulus_native_cut import configure
import check_strong_twisted_annulus as band


def orbits(permutation):
    unseen = set(permutation)
    result = []
    while unseen:
        first = next(iter(unseen))
        current, cycle = first, []
        while current in unseen:
            unseen.remove(current)
            cycle.append(current)
            current = permutation[current]
        assert current == first
        result.append(cycle)
    return result


def terminal_pentacaps(height, row_index, twist):
    model = assemble(wheel(5), wheel(5), height, twist)
    dual, incident, around, orders = native(model)
    row = [('row', row_index, i) for i in range(5)]
    opened = dual.copy()
    opened.remove_edges_from(incident[frozenset((row[i], row[(i+1)%5]))]
                             for i in range(5))
    shores = sorted(nx.connected_components(opened), key=lambda s: (len(s), min(s)))
    assert len(shores) == 2
    records = []
    for shore in shores:
        steps = 0
        while len(shore) > 15:
            boundary = outer_boundary(shore, orders)
            assert len(boundary) == 10
            shore = shore - set(boundary)
            steps += 1
        boundary = outer_boundary(shore, orders)
        assert len(shore) == 15 and len(boundary) == 10
        interior = shore - set(boundary)
        assert len(interior) == 5
        centres = [v for v, faces in around.items() if faces == interior]
        assert len(centres) == 1
        centre = centres[0]
        assert model['graph'].degree(centre) == 5
        assert all(model['graph'].degree(v) == 5 for v in model['graph'][centre])
        rho = {}
        for v in shore:
            star = [w for w in orders[v] if w in shore]
            rho.update({(v, w): (v, star[(i+1)%len(star)])
                        for i, w in enumerate(star)})
        phi = {d: rho[(d[1], d[0])] for d in rho}
        faces = orbits(phi)
        assert sorted(map(len, faces)) == [5]*6 + [10]
        outside = [face for face in faces if len(face) == 10]
        assert {d[0] for d in outside[0]} == set(boundary)
        records.append(dict(previous_peels=steps, shore_vertices=15, boundary_length=10,
                            inner_face_lengths=[5]*6, strict_interior_vertices=5,
                            source_degree=5, neighbour_degrees=[5]*5))
    return dict(source_vertices=len(model['vertices']), height=height,
                row=row_index, twist=twist, terminal_shores=records)


def actual_wheel_carrier(model):
    graph, rings = model['graph'], model['rings']
    hub = next(v for v in sorted(graph)
               if graph.degree(v) == 6 and all(graph.degree(w) == 6 for w in graph[v]))
    petals = rings[hub]
    assert len(petals) == len(set(petals)) == 6
    hats = []
    for i, v in enumerate(petals):
        w = petals[(i+1)%6]
        other = [next(x for x in triangle if x not in (v, w))
                 for triangle in model['triangles'] if v in triangle and w in triangle]
        assert len(other) == 2 and hub in other
        hats.append(next(x for x in other if x != hub))
    assert len(set(hats)) == 6 and not set(hats) & {hub, *petals}
    assert graph.subgraph(hats).number_of_edges() == 0
    assert graph.subgraph(petals).number_of_edges() == 6
    free = []
    for i, v in enumerate(petals):
        known = {hub, petals[(i-1)%6], petals[(i+1)%6], hats[(i-1)%6], hats[i]}
        assert len(known) == 5 and known <= set(graph[v])
        remaining = set(graph[v])-known
        assert len(remaining) == 1
        free.append(remaining.pop())
    cluster = {hub, *petals, *hats}
    assert len(cluster) == 13 and not cluster & set(free)
    boundary = {w for v in cluster for w in graph[v] if w not in cluster}
    assert nx.is_connected(graph.subgraph(boundary))
    assert nx.is_connected(graph.subgraph(cluster))
    quotient = {v: -1 if v in cluster else v for v in graph}
    source = model['source']
    alpha = lambda d: (d[0], not d[1])
    kept = {d for d in source if quotient[source[d]] != quotient[source[alpha(d)]]}
    assert all(alpha(d) in kept for d in kept)
    face = {}
    for d in kept:
        following = model['phi'][d]
        steps = 1
        while following not in kept:
            following = model['phi'][following]
            steps += 1
            assert steps <= 3
        face[d] = following
    assert set(face.values()) == kept
    reverse_face = {v: k for k, v in face.items()}
    node = {d: alpha(reverse_face[d]) for d in kept}
    nodes, faces = orbits(node), orbits(face)
    labels = [{quotient[source[d]] for d in cycle} for cycle in nodes]
    assert all(len(label) == 1 for label in labels)
    actual_labels = [next(iter(label)) for label in labels]
    assert len(set(actual_labels)) == len(actual_labels) == len(graph)-12
    assert set(actual_labels) == set(quotient.values())
    assert len(source)-len(kept) == 48
    assert len(nodes)-len(kept)//2+len(faces) == 2
    assert all(len(f) in (2, 3) for f in faces)
    assert all(quotient[source[d]] != quotient[source[alpha(d)]] for d in kept)
    dual = nx.MultiGraph()
    dual.add_nodes_from(range(len(faces)))
    face_id = {d: i for i, cycle in enumerate(faces) for d in cycle}
    used_edges = set()
    for d in kept:
        if d[0] in used_edges:
            continue
        used_edges.add(d[0])
        dual.add_edge(face_id[d], face_id[alpha(d)])
    assert nx.is_connected(dual)
    # A bridge of a multigraph is a bridge of its simple projection with
    # multiplicity one. Retain the actual parallel edges in this test.
    assert all(dual.number_of_edges(u, v) > 1 for u, v in nx.bridges(nx.Graph(dual)))
    assert all(dual.degree(v) == len(faces[v]) for v in dual)
    target_degrees = Counter(map(len, nodes))
    return dict(source_vertices=len(graph), hub=hub, cluster_vertices=13,
                free_vertices=len(set(free)), boundary_vertices=len(boundary),
                source_darts=len(source), target_darts=len(kept), dart_drop=48,
                target_vertices=len(nodes), target_edges=len(kept)//2,
                target_faces=len(faces), euler=2,
                target_degree_histogram=dict(sorted(target_degrees.items())),
                target_face_length_histogram=dict(sorted(Counter(map(len, faces)).items())),
                faithful_actual_quotient_nodes=True, dual_planar_bridgeless_precubic=True,
                remains_five_six=set(target_degrees) <= {5, 6})


def main():
    small = [terminal_pentacaps(*args) for args in [(2, 1, 2), (5, 2, 4)]]
    directory = Path(__file__).resolve().parent
    witness = json.loads((directory/'boundary-release-core-witness.json').read_text())
    original = sphere(witness)
    assert len(original['vertices']) == 4539
    configure(original)
    rows, _ = band.develop((1159, 1160))
    residual, shortening = band.shorten(rows, return_model=True)
    assert len(residual['vertices']) == 4327 and shortening['dart_drop'] == 1272
    large = [actual_wheel_carrier(model) for model in (original, residual)]
    print(json.dumps(dict(status='native pentacap and actual wheel-carrier controls passed',
                         pentacaps=small, wheels=large,
                         scope='Four fixed terminal shores and two preserved large native sources. '
                               'No universal source theorem or target colouring is inferred '
                               'from these finite geometry checks.'), indent=2))


if __name__ == '__main__':
    main()
