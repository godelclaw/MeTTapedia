#!/usr/bin/env python3
"""Replay cyclic folds and shared polygon normalization on native spheres.

The source fields come from the existing antiprism operation. No colouring
solver, field table or complete Four Colour theorem is used. Both spherical
maps and every reconstructed edge are checked independently.
"""
from collections import Counter
from itertools import combinations
import json

from check_boundary_release_core import triangulations
from check_supplied_fan_geometry import capped_cylinder, fill, native, old_edge, three_colour


def base_field(width):
    model = native(*capped_cylinder(width, 2))
    top = lambda i: 2+i % width
    bottom = lambda i: 2+width+i % width
    if width % 2:
        roots = {top(1): top(2), bottom(2): bottom(3), bottom(width-1): top(0)}
        roots.update({top(i): bottom(i-1) for i in range(5, width-1, 2)})
    else:
        roots = {top(i): bottom(i-1) for i in range(0, width, 2)}
    selected = {v: model['rings'][v].index(root) for v, root in roots.items()}
    smaller = fill(model, selected)
    field = three_colour(smaller)
    field.update({v: 3 for v in selected})
    assert all(field[u] != field[v] for u, v in model['graph'].edges())
    return field


def projection(width, pairs, vertex):
    if vertex < 2:
        return vertex
    row, column = divmod(vertex-2, width)
    level = row % 2 if row <= 2*pairs else row-2*pairs
    shift = row//2 if row <= 2*pairs else pairs
    return 2+width*level+(column+shift) % width


def polygon_output(model, initial):
    field = dict(initial)
    graph = model['graph']
    # Saturation only removes fourth-colour vertices, retaining properness.
    for v in sorted(graph):
        if field[v] == 3:
            missing = set(range(3))-{field[w] for w in graph[v]}
            if missing:
                field[v] = min(missing)
    selected = {v for v in graph if field[v] == 3}
    assert selected
    assert all(not graph.has_edge(u, v) for u, v in combinations(selected, 2))
    assert all(field[u] != field[v] for u, v in graph.edges())
    faces = [t for t in model['triangles'] if selected.isdisjoint(t)]
    metadata = [None]*len(faces)
    for hub in sorted(selected):
        ring = list(reversed(model['rings'][hub]))
        assert len(ring) in (5, 6)
        choices = triangulations(tuple(range(len(ring))))
        legal = [ts for ts in choices if all(len({field[ring[i]] for i in t}) == 3 for t in ts)]
        assert legal, (hub, [field[v] for v in ring])
        for t in legal[0]:
            faces.append(tuple(ring[i] for i in t))
            metadata.append((hub, ring))

    def edge_of(face, position, a, b):
        info = metadata[face]
        if info is None:
            return old_edge(a, b)
        hub, ring = info
        if (ring.index(a)-ring.index(b)) % len(ring) in (1, len(ring)-1):
            return old_edge(a, b)
        return 'fill', hub, min(a, b), max(a, b)

    smaller = native([v for v in model['vertices'] if v not in selected], faces, edge_of)
    assert all(len(ring) % 2 == 0 for ring in smaller['rings'].values())
    assert all(field[u] != field[v] for u, v in smaller['graph'].edges())
    assert all(field[v] < 3 for v in smaller['vertices'])
    assert len(model['source'])-len(smaller['source']) == 6*len(selected)
    assert all(old_edge(u, v) in smaller['edges'] for u, v in graph.edges()
               if u not in selected and v not in selected)
    reconstructed = {v: 3 if v in selected else field[v] for v in graph}
    assert all(reconstructed[u] != reconstructed[v] for u, v in graph.edges())
    return dict(holes=len(selected), hole_degrees=dict(Counter(graph.degree(v) for v in selected)),
                output_vertices=len(smaller['vertices']), actual_dart_drop=6*len(selected),
                spherical_output=True, even_output=True, complete_shared_reconstruction=True)


def replay(width, pairs):
    shorter = native(*capped_cylinder(width, 2))
    source = native(*capped_cylinder(width, 2*pairs+2))
    read = lambda v: projection(width, pairs, v)
    assert all(shorter['graph'].has_edge(read(u), read(v)) for u, v in source['graph'].edges())
    assert len(source['source'])-len(shorter['source']) == 12*pairs*width
    original = base_field(width)
    full = {v: original[read(v)] for v in source['vertices']}
    assert all(full[u] != full[v] for u, v in source['graph'].edges())
    first = [2+i for i in range(width)]
    last = [2+width*(2*pairs+1)+i for i in range(width)]
    assert all(read(v) == v for v in first)
    assert all(read(v) == 2+width+(i+pairs) % width for i, v in enumerate(last))
    if pairs % width == 0:
        assert all(read(v) == 2+width+i for i, v in enumerate(last))
    return dict(circumference=width, removed_row_pairs=pairs,
                source_vertices=len(source['vertices']), shorter_vertices=len(shorter['vertices']),
                fold_dart_drop=12*pairs*width, whole_field_lift=True,
                last_boundary_shift=pairs % width, both_boundaries_fixed=pairs % width == 0,
                polygon=polygon_output(source, full))


def main():
    cases = [replay(width, pairs) for width, pairs in
             [(5, 1), (5, 4), (5, 5), (5, 13), (6, 1), (6, 5), (6, 6), (6, 14)]]
    print(json.dumps(dict(status='solver-free native cyclic-fold replay passed', cases=cases,
                         scope='Explicit cylindrical sources; arbitrary native annulus extraction and universal collision supply remain open.'), indent=2))


if __name__ == '__main__':
    main()
