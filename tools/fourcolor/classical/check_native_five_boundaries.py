#!/usr/bin/env python3
"""Read the actual induced dual rotations at four fixed five-cycle cuts."""
from collections import defaultdict
from itertools import combinations
import json
import networkx as nx

from check_arbitrary_cap_band import assemble, wheel
from check_thin_cap_palette_obstruction import models
from check_native_five_cut_geometry import read_cut


def oriented_edges(cycle):
    return frozenset((cycle[i], cycle[(i+1) % len(cycle)]) for i in range(len(cycle)))


def boundaries(model, row):
    record = read_cut(model, row)
    incident = defaultdict(list)
    for f, triangle in enumerate(model['triangles']):
        for edge in combinations(triangle, 2):
            incident[frozenset(edge)].append(f)
    dual = nx.Graph()
    dual.add_nodes_from(range(len(model['triangles'])))
    dual.add_edges_from(incident.values())
    opened = dual.copy()
    opened.remove_edges_from(incident[frozenset((row[i], row[(i+1) % 5]))] for i in range(5))
    shores = sorted(nx.connected_components(opened), key=lambda s: (len(s), min(s)))
    face_index = {frozenset(t): f for f, t in enumerate(model['triangles'])}
    orders = {}
    for f, triangle in enumerate(model['triangles']):
        orders[f] = [next(g for g in incident[frozenset((triangle[i], triangle[(i+1) % 3]))] if g != f)
                     for i in range(3)]
    results = []
    for shore in shores:
        subgraph = dual.subgraph(shore)
        assert nx.is_connected(subgraph) and not list(nx.bridges(subgraph))
        rho = {}
        for f in shore:
            star = [g for g in orders[f] if g in shore]
            assert len(star) in (2, 3)
            rho.update({(f, g): (f, star[(i+1) % len(star)]) for i, g in enumerate(star)})
        phi = {dart: rho[(dart[1], dart[0])] for dart in rho}
        unseen = set(phi)
        faces = []
        while unseen:
            root = min(unseen)
            current = root
            cycle = []
            while current not in cycle:
                assert current in unseen
                unseen.remove(current)
                cycle.append(current)
                current = phi[current]
            assert current == root
            faces.append(cycle)
        pure = set()
        for v, star in model['rings'].items():
            cycle = [face_index[frozenset((v, star[i], star[(i-1) % len(star)]))]
                     for i in range(len(star))]
            if set(cycle) <= shore:
                pure.add(oriented_edges(cycle))
        all_faces = {frozenset(face) for face in faces}
        assert pure <= all_faces
        outer = [face for face in faces if frozenset(face) not in pure]
        assert len(outer) == 1
        outer = outer[0]
        vertices = [d[0] for d in outer]
        assert len(vertices) == len(set(vertices))
        ports = {v for v in shore if any(w not in shore for w in dual[v])}
        assert len(ports) == 5 and ports <= set(vertices)
        results.append(dict(shore_vertices=len(shore), actual_simple_boundary_length=len(outer),
                            actual_port_vertices=5, every_port_on_same_boundary=True,
                            induced_shore_bridge_free=True))
    total = sum(r['actual_simple_boundary_length'] for r in results)
    assert total <= record['remaining_face_occurrences'] <= 20
    if not record['degree_five_fillings']:
        assert [r['actual_simple_boundary_length'] for r in results] == [10, 10]
    return dict(cut=record, shores=results, joint_boundary_length=total)


def main():
    checks = []
    for height, index, twist in [(1, 0, 0), (2, 1, 2), (5, 2, 4)]:
        model = assemble(wheel(5), wheel(5), height, twist)
        checks.append(boundaries(model, [('row', index, i) for i in range(5)]))
    residual, _, _, _, _ = models()
    centre = next(v for v in sorted(residual['graph']) if residual['graph'].degree(v) == 5)
    checks.append(boundaries(residual, residual['rings'][centre]))
    print(json.dumps(dict(status='fixed native simple-boundary replays passed', cases=checks,
                         scope='Actual induced rotations, complete simple outer circuits and all cut ports are checked. Length ten on each unfilled example is program evidence; no universal ten-cycle or cylinder classification is inferred.'), indent=2))


if __name__ == '__main__':
    main()
