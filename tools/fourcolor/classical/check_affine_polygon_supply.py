#!/usr/bin/env python3
"""Solver-free affine polygon reductions on the saved geodesic spheres.

The coarse colouring is reconstructed from the three antiprism fan holes.
Fine colours are barycentric sums in F2 squared. Independent fourth-colour
vertices are removed and their actual rings triangulated with the three
retained colours. This is a finite replay alongside the uniform Lean law.
"""
import argparse
import json
from collections import Counter
from functools import reduce
from itertools import combinations
from operator import xor
from pathlib import Path

from check_supplied_fan_geometry import (
    capped_antiprism, refine, native, fill, three_colour, old_edge,
)
from check_polygonal_hole_geometry import triangulations


def coarse_colouring():
    base = native(*capped_antiprism(5))
    roots = {3: 4, 9: 10, 11: 2}
    output = fill(base, {v: base['rings'][v].index(w) for v, w in roots.items()})
    colours = three_colour(output)
    colours.update({v: 3 for v in roots})
    assert all(colours[a] != colours[b] for a, b in base['graph'].edges())
    return colours


def replay(frequency):
    base = coarse_colouring()
    vertices, faces, readings = refine(*capped_antiprism(5), frequency)
    original = native(vertices, faces)
    colours = {v: reduce(xor, (base[u] for u, w in weights if w % 2), 0)
               for weights, v in readings.items()}
    assert all(colours[a] != colours[b] for a, b in original['graph'].edges())
    assert all(len({colours[w] for w in original['rings'][v]}) == 3 for v in vertices)
    selected = {v for v in vertices if colours[v] == 3}
    assert selected
    assert all(not original['graph'].has_edge(a, b) for a, b in combinations(selected, 2))
    kept_faces = [t for t in faces if not selected.intersection(t)]
    metadata = [None] * len(kept_faces)
    degrees = Counter()
    for v in sorted(selected):
        n = len(original['rings'][v])
        ring = [original['rings'][v][-i % n] for i in range(n)]
        triangles = next(ts for ts in triangulations(tuple(range(n)))
                         if all(len({colours[ring[i]] for i in t}) == 3 for t in ts))
        degrees[n] += 1
        for t in triangles:
            kept_faces.append(tuple(ring[i] for i in t))
            metadata.append((v, ring))

    def edge_of(face, _side, a, b):
        if metadata[face] is None:
            return old_edge(a, b)
        v, ring = metadata[face]
        if (ring.index(a) - ring.index(b)) % len(ring) in (1, len(ring)-1):
            return old_edge(a, b)
        return ('fill', v, min(a, b), max(a, b))

    output = native([v for v in vertices if v not in selected], kept_faces, edge_of)
    assert all(len(ring) % 2 == 0 for ring in output['rings'].values())
    assert all(colours[a] != colours[b] for a, b in output['graph'].edges())
    assert all(old_edge(a, b) in output['edges'] for a, b in original['graph'].edges()
               if a not in selected and b not in selected)
    assert len(original['source']) - len(output['source']) == 6 * len(selected)
    rebuilt = three_colour(output)
    rebuilt.update({v: 3 for v in selected})
    assert all(rebuilt[a] != rebuilt[b] for a, b in original['graph'].edges())
    return dict(frequency=frequency, input_vertices=len(vertices),
                selected=len(selected), selected_degrees=dict(degrees),
                output_vertices=len(output['vertices']), dart_drop=6*len(selected),
                native_sphere=True, retained_edges=True, complete_reconstruction=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    report = dict(status='Exact finite program checks, not Lean certificates',
                  selection='Affine F2 squared coordinates from the antiprism repair',
                  cases=[replay(k) for k in (2, 3, 5)])
    text = json.dumps(report, indent=2) + '\n'
    if args.output:
        args.output.write_text(text)
    print(text, end='')


if __name__ == '__main__':
    main()
