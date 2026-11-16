#!/usr/bin/env python3
"""Construct even native disk doubles and pull back complete exterior fields.

This checks block geometry on specified sources. Universal extraction of
the blocks from an arbitrary connected defect region is not proved here.
No colouring solver or stored colouring table is used.
"""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path

import networkx as nx
from networkx.algorithms.approximation import steiner_tree

from check_boundary_release_core import sphere, exterior_field
from check_supplied_fan_geometry import (
    native, three_colour, capped_cylinder, capped_antiprism, refine,
)


def block_double(model, vertices):
    graph = model['graph'].subgraph(vertices)
    if len(vertices) < 3:
        assert len(vertices) == 2 and graph.number_of_edges() == 1
        return dict(zip(sorted(vertices), range(2))), dict(vertices=2, bridge=True)
    assert nx.is_biconnected(graph)
    faces = [t for t in model['triangles'] if set(t) <= vertices]
    assert len(vertices)-graph.number_of_edges()+len(faces) == 1
    incidence = Counter(frozenset(e) for t in faces for e in combinations(t, 2))
    assert set(incidence) == {frozenset(e) for e in graph.edges()}
    assert set(incidence.values()) <= {1, 2}
    boundary = {e for e, count in incidence.items() if count == 1}
    cycle = nx.Graph()
    cycle.add_edges_from(tuple(e) for e in boundary)
    assert nx.is_connected(cycle) and all(d == 2 for _, d in cycle.degree())
    boundary_vertices = set(cycle)
    assert all(graph.degree(v) % 2 == 0
               and graph.degree(v) == model['graph'].degree(v)
               for v in vertices-boundary_vertices)

    def lift(sheet, v):
        return (0 if v in boundary_vertices else sheet+1, v)

    double_faces = [tuple(lift(side, v) for v in (t if side == 0 else reversed(t)))
                    for side in (0, 1) for t in faces]

    def edge_of(face, _index, a, b):
        old = frozenset((a[1], b[1]))
        key = tuple(sorted(old))
        # Nonboundary chords keep distinct front/back edge identities.
        return (('boundary', key) if old in boundary
                else ('sheet', face//len(faces), key))

    double = native(sorted({v for t in double_faces for v in t}), double_faces, edge_of)
    assert len(double['vertices']) == 2*len(vertices)-len(boundary_vertices)
    assert len(double['edges']) == 2*graph.number_of_edges()-len(boundary)
    assert all(len(row) % 2 == 0 for row in double['rings'].values())
    field = three_colour(double)
    front = {v: field[lift(0, v)] for v in vertices}
    assert all(front[u] != front[v] for u, v in graph.edges())
    return front, dict(vertices=len(vertices), boundary=len(boundary_vertices),
                       doubled_vertices=len(double['vertices']),
                       doubled_darts=len(double['source']), even_spherical_double=True)


def exterior(model, region):
    assert nx.is_connected(model['graph'].subgraph(region))
    assert all(v in region for v, d in model['graph'].degree() if d % 2)
    graph = model['graph'].subgraph(set(model['graph'])-region)
    blocks = list(nx.biconnected_components(graph))
    fields = [block_double(model, vertices) for vertices in blocks]
    component = {v: j for j, vertices in enumerate(nx.connected_components(graph))
                 for v in vertices}
    started, field, pending, trace = set(), {}, list(range(len(blocks))), []
    while pending:
        progress = False
        for j in pending[:]:
            hits = blocks[j] & set(field)
            if len(hits) > 1:
                continue
            owner = component[next(iter(blocks[j]))]
            if not hits and owner in started:
                continue
            local, receipt = fields[j]
            at = next(iter(hits)) if hits else None
            shift = 0 if at is None else (field[at]-local[at]) % 3
            aligned = {v: (a+shift) % 3 for v, a in local.items()}
            assert all(aligned[v] == field[v] for v in hits)
            field.update(aligned)
            started.add(owner)
            pending.remove(j)
            trace.append(receipt)
            progress = True
        assert progress
    field.update({v: 0 for v in graph if v not in field})
    assert all(field[u] != field[v] for u, v in graph.edges())
    return field, dict(source_vertices=len(model['vertices']), region=len(region),
                       exterior=len(graph), components=nx.number_connected_components(graph),
                       blocks=trace, actual_exterior_edges=graph.number_of_edges(),
                       complete_exterior_field=True)


def main():
    directory = Path(__file__).resolve().parent
    witness = json.loads((directory/'boundary-release-core-witness.json').read_text())
    model = sphere(witness)
    cases = [('minimum-region4539', model, set(witness['region']))]
    for width, height in [(5, 12), (6, 15)]:
        model = native(*capped_cylinder(width, height))
        terminals = [v for v, d in model['graph'].degree() if d == 5]
        cases.append((f'cylinder{width}-{height}', model,
                      set(steiner_tree(model['graph'], terminals))))
    for frequency in (2, 5):
        vs, fs, _ = refine(*capped_antiprism(5), frequency)
        model = native(vs, fs)
        terminals = [v for v, d in model['graph'].degree() if d == 5]
        cases.append((f'icosahedron-frequency{frequency}', model,
                      set(steiner_tree(model['graph'], terminals))))
    results = []
    for name, model, region in cases:
        field, receipt = exterior(model, region)
        receipt['source'] = name
        if name == 'minimum-region4539':
            original = exterior_field(model, region, witness['palette_anchors'])
            palette = {a: {original[v] for v in field if field[v] == a} for a in range(3)}
            assert all(len(values) == 1 for values in palette.values())
            assert len({next(iter(values)) for values in palette.values()}) == 3
            receipt['same_as_obstructed_exterior_up_to_one_palette'] = True
        results.append(receipt)
    print(json.dumps(dict(status='native disk doubling and shared block gluing passed',
                          cases=results,
                          scope='Specified source geometry and exterior fields; '
                                'no universal block supplier or interior extension.'), indent=2))


if __name__ == '__main__':
    main()
