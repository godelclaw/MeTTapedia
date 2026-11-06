#!/usr/bin/env python3
"""Replay a connected-region obstruction without a colouring search solver."""
import argparse
import itertools
import json
from pathlib import Path

import networkx as nx

from check_supplied_fan_geometry import capped_antiprism, refine, native


def replay(witness):
    vertices, faces, _ = refine(*capped_antiprism(5), witness['frequency'])
    sphere = native(vertices, faces)
    graph = sphere['graph']
    allowed = set(witness['allowed'])
    outside = set(vertices) - allowed
    assert len(vertices) == 252
    assert set(dict(graph.degree()).values()) == {5, 6}
    assert nx.is_connected(graph.subgraph(allowed))
    defects = {v for v in vertices if graph.degree(v) == 5}
    assert len(defects) == 12 and defects <= allowed
    assert nx.is_connected(graph.subgraph(outside))
    triangle = witness['triangle']
    assert len(set(triangle)) == 3 and set(triangle) <= outside
    assert all(graph.has_edge(a, b) for a, b in itertools.combinations(triangle, 2))

    # A chain of two triangles sharing an edge identifies their third
    # colours in every three-colouring, not just in one computed witness.
    for side in ('left', 'right'):
        centre = witness[side]
        assert centre in allowed
        for neighbour, target in zip(witness[side + '_neighbours'], triangle):
            assert graph.has_edge(centre, neighbour)
            chain = witness['equality_paths'][str(neighbour)]
            path, shared = chain['vertices'], chain['shared_edges']
            assert path[0] == neighbour and path[-1] == target
            assert set(path) <= outside and len(shared) + 1 == len(path)
            for x, y, (a, b) in zip(path, path[1:], shared):
                assert {a, b} <= outside
                assert all(graph.has_edge(u, v) for u, v in
                           [(a, b), (x, a), (x, b), (y, a), (y, b)])
    assert graph.has_edge(witness['left'], witness['right'])

    # Independently show that the exterior really is three-colourable.
    equal = nx.Graph()
    equal.add_nodes_from(outside)
    edge_thirds = {}
    for face in faces:
        if set(face) <= outside:
            for a, b in itertools.combinations(face, 2):
                edge_thirds.setdefault(tuple(sorted((a, b))), []).append(
                    next(v for v in face if v not in (a, b)))
    for thirds in edge_thirds.values():
        if len(thirds) == 2:
            equal.add_edge(*thirds)
    components = list(nx.connected_components(equal))
    assert len(components) == 3
    colour = {v: i for i, component in enumerate(components) for v in component}
    assert all(colour[a] != colour[b] for a, b in graph.subgraph(outside).edges())

    return dict(status='exact solver-free obstruction replay passed',
                input_vertices=len(vertices), allowed_vertices=len(allowed),
                exterior_vertices=len(outside), allowed_connected=True,
                contains_all_twelve_defects=True, exterior_three_colourable=True,
                forced_adjacent_fourth_colour_vertices=[witness['left'], witness['right']],
                conclusion='No four-colouring confines colour four to this connected region; hence no cancelling independent polygon program is supported there',
                scope='This specified connected region; minimum cardinality is not claimed. Wider regions and other selections are not excluded.',
                lean_principle='FourColor.ConnectedRegionObstruction.excludes_cancellation',
                physical_fixture_status='Exact program check, not a native Lean sphere certificate')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--witness', type=Path,
                        default=Path(__file__).with_name('connected-region-obstruction-witness.json'))
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    result = replay(json.loads(args.witness.read_text()))
    text = json.dumps(result, indent=2) + '\n'
    if args.output:
        args.output.write_text(text)
    print(text, end='')


if __name__ == '__main__':
    main()
