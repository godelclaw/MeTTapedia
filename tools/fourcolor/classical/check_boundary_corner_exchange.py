#!/usr/bin/env python3
"""Replay two small exterior exchanges on the preserved native sphere.

The sphere and source field come from the public minimum-region fixture.
Only the exterior is coloured here. The interior extension and geometric
core elimination are separate obligations.
"""
import json
from pathlib import Path

import networkx as nx

from check_boundary_release_core import exterior_field, sphere


def check():
    source = Path(__file__).resolve().parent / 'boundary-release-core-witness.json'
    witness = json.loads(source.read_text())
    native = sphere(witness)
    graph = native['graph']
    region = set(witness['region'])
    outside = set(graph) - region
    colours = exterior_field(native, region, witness['palette_anchors'])
    operations = [(3918, 1), (4166, 0)]
    rows = []
    releases = set()
    changed = {}
    for vertex, target in operations:
        assert vertex in outside and colours[vertex] != target
        neighbours = set(graph[vertex]) & outside
        cut = {u for u in neighbours if colours[u] == target}
        assert len(neighbours) <= 4 and len(cut) <= 2
        assert all(not graph.has_edge(u, v) for u in cut for v in cut)
        field = {u: target if u == vertex else 3 if u in cut else colours[u]
                 for u in outside}
        assert all(field[u] != field[v] for u, v in graph.subgraph(outside).edges())
        assert all(field[u] == colours[u] for u in outside - cut - {vertex})
        rows.append(dict(vertex=vertex, old_colour=colours[vertex], target=target,
                         exterior_neighbours=len(neighbours), released_vertices=sorted(cut)))
        releases.update(cut)
        changed[vertex] = target
    assert nx.shortest_path_length(graph, *changed) == 5
    assert not releases.intersection(changed)
    assert all(not graph.has_edge(u, v) for u in releases for v in releases)
    joint = {u: changed[u] if u in changed else 3 if u in releases else colours[u]
             for u in outside}
    assert all(joint[u] != joint[v] for u, v in graph.subgraph(outside).edges())
    return dict(status='independent literal exterior replay passed',
                source_vertices=len(graph), region_vertices=len(region),
                source_exterior_vertices=len(outside), operations=rows,
                joint_releases=len(releases), joint_changed_nonfour_vertices=len(changed),
                scope='Exterior exchange only; complete interior choice and strict core elimination remain open.')


if __name__ == '__main__':
    print(json.dumps(check(), indent=2))
