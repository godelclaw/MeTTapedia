#!/usr/bin/env python3
"""Link the Lean facial metadata to the literal ordered native exterior.

This replays the previously checked incidence bridge, recovers every face
from the source rotation, and checks the small facial counting identities.
The universal Lean results and their dependency audit are recorded
separately. This program supplies no successful Kempe selector.
"""
from __future__ import annotations

import argparse
import ast
from collections import Counter
import hashlib
from itertools import product
import json
from pathlib import Path
import re

import check_kempe_defect_cut_law as cut
import check_l0_defect_selector as native

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
LEAN = REPO / 'lean/mettapedia/Mettapedia/GraphTheory/FourColor'


def replay():
    previous = cut.replay()
    fixture_path = HERE / 'l0-defect-selector-input.json'
    fixture = json.loads(fixture_path.read_text())
    rotation = {int(v): ws for v, ws in fixture['smaller_rotation'].items()}
    path, ports = fixture['path'], [tuple(p) for p in fixture['ports']]
    retained, edges, _, _ = native.data(rotation, path, ports)
    faces, labels, outer = native.open_geometry(rotation, retained, ports)
    ids = {e: i for i, e in enumerate(edges)}
    cycles = sorted((tuple(ids[native.edge(*dart)] for dart in face)
                     for f, face in enumerate(faces) if f != outer),
                    key=lambda c: (len(c), c))
    pentagons = [list(c) for c in cycles if len(c) == 5]
    hexagons = [list(c) for c in cycles if len(c) == 6]
    assert len(pentagons) == 10 and len(hexagons) == 6 and len(faces) == 17
    assert len(cycles) == len(pentagons) + len(hexagons)
    outside = {ids[native.edge(*dart)] for dart in faces[outer]
               if native.edge(*dart) in ids}
    source = (LEAN / 'KempeDefectFaceBalanceNative.lean').read_text()
    assert cut.vector(source, 'pentagon') == pentagons
    assert cut.vector(source, 'hexagon') == hexagons
    found = re.search(r'^def outerEdges : Finset Internal := (\{[^\n]*\})$',
                      source, re.MULTILINE)
    assert found is not None and ast.literal_eval(found.group(1)) == outside
    complete_faces = [set(c) for c in cycles] + [outside]
    assert all(sum(e in face for face in complete_faces) == 2 for e in range(len(edges)))
    assert all(labels[u, v] != labels[v, u] for u, v in edges)

    index = {v: i for i, v in enumerate(retained)}
    ends = [(index[u], index[v]) for u, v in edges]
    incidence_source = (LEAN / 'KempeDefectCutLawNative.lean').read_text()
    stars = cut.vector(incidence_source, 'star')
    for cycle in cycles:
        assert len(cycle) == len(set(cycle))
        for p, e in enumerate(cycle):
            before, after = cycle[p - 1], cycle[(p + 1) % len(cycle)]
            u, v = ends[e]
            a, b = stars[u].index(e), stars[v].index(e)
            assert ((stars[u][(a - 1) % 3] == before and stars[v][(b + 1) % 3] == after)
                    or (stars[v][(b - 1) % 3] == before and stars[u][(a + 1) % 3] == after))
    small_counts = {}
    for size in (5, 6):
        counts = Counter()
        for word in product(range(3), repeat=size):
            if all(word[p] != word[(p + 1) % size] for p in range(size)):
                counts[sum(word[p - 1] != word[(p + 1) % size] for p in range(size))] += 1
        assert set(counts) == ({3} if size == 5 else {0, 2, 4, 6})
        assert sum(counts.values()) == (30 if size == 5 else 66)
        small_counts[str(size)] = {str(k): v for k, v in sorted(counts.items())}
    assignment = tuple(cut.vector(incidence_source, 'assignment'))
    ns = set(native.defects(tuple(c + 1 for c in assignment), rotation, path, ports, edges))
    degrees = [len(ns & face) for face in complete_faces]
    for cycle, degree in zip(cycles, degrees):
        assert degree == sum(assignment[cycle[p - 1]] != assignment[cycle[(p + 1) % len(cycle)]]
                             for p in range(len(cycle)))
        assert (degree == 3 if len(cycle) == 5 else degree in (0, 2, 4, 6))
    active_bounded = sum(d != 0 for d in degrees[:-1])
    active = sum(d != 0 for d in degrees)
    assert sum(degrees) == 2 * len(ns)
    assert active_bounded + 5 <= len(ns) and active + 4 <= len(ns)
    paths = [fixture_path, LEAN / 'KempeDefectFaceBalance.lean',
             LEAN / 'KempeDefectFaceBalanceNative.lean',
             LEAN / 'KempeDefectFaceBalanceAudit.lean', Path(__file__).resolve()]
    return {'scope': 'Exact facial incidence and cyclic-order source bridge; universal counting is proved separately in Lean.',
            'vertices': len(retained), 'internal_edges': len(edges), 'ports': len(ports),
            'bounded_pentagons': len(pentagons), 'bounded_hexagons': len(hexagons),
            'outside_faces': 1, 'all_internal_edges_have_two_distinct_faces': True,
            'complete_facial_metadata_matches_Lean': True,
            'ordered_facial_slots_match_actual_stars': True,
            'endpoint_geometry': previous['endpoint_face_counts'],
            'proper_small_cycle_counts': small_counts,
            'existing_field': {'defects': len(ns), 'active_bounded_faces': active_bounded,
                               'active_faces': active, 'outside_degree': degrees[-1],
                               'double_count': sum(degrees)},
            'new_colouring_table_bytes': 0, 'successful_L0_selector_proved': False,
            'sha256': {str(p.relative_to(REPO)): hashlib.sha256(p.read_bytes()).hexdigest()
                       for p in paths}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    result = replay()
    if args.check:
        saved = json.loads((HERE / 'kempe-defect-face-balance-measurements.json').read_text())
        assert result == saved['program_result']
        print('Joint facial balance: complete native faces, cyclic stars, small-cycle counts and exact edge surplus passed.')
    else:
        print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
