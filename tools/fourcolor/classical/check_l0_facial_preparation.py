#!/usr/bin/env python3
"""Replay the literal source and hexagonal preparation of a passive-cut law.

The universal passive-cut law and its literal histories are Lean results.
Endpoint geometry and absolute class minimality are separate program checks.
This replay neither supplies a general successful selector nor compresses
the configuration catalogue.
"""
from __future__ import annotations

import argparse
import ast
import hashlib
import json
from pathlib import Path
import re

import check_kempe_defect_cut_law as chart
import check_kempe_defect_face_balance as facial
import check_l0_defect_selector as n

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
LEAN = REPO / 'lean/mettapedia/Mettapedia/GraphTheory/FourColor'


def replay():
    chart_result = chart.replay()
    facial.replay()
    source = HERE / 'l0-defect-selector-input.json'
    fixture = json.loads(source.read_text())
    minimum_check = n.replay(fixture)
    rotation = {int(v): ws for v, ws in fixture['smaller_rotation'].items()}
    larger = {int(v): ws for v, ws in fixture['larger_rotation'].items()}
    path, ports = fixture['path'], [tuple(p) for p in fixture['ports']]
    retained, edges, _, _ = n.data(rotation, path, ports)
    positions = {v: i for i, v in enumerate(retained)}
    text = (LEAN / 'L0FacialPreparation.lean').read_text()
    first = tuple(c + 1 for c in chart.vector(text, 'inputAssignment'))
    assert first == tuple(fixture['initial_field'])
    found = re.search(r'^def regionVertices : Finset Vertex := (\{[^\n]*\})$', text, re.MULTILINE)
    assert found is not None
    region_positions = ast.literal_eval(found.group(1))
    region = {v for v in retained if positions[v] in region_positions}
    faces, _, outside = n.open_geometry(rotation, retained, ports)
    candidates = [f for i, f in enumerate(faces) if i != outside and len(f) == 6
                  and {u for u, _ in f} == region]
    assert len(candidates) == 1
    edgeid = {e: i for i, e in enumerate(edges)}
    face_edges = tuple(sorted(edgeid[n.edge(u, v)] for u, v in candidates[0]))
    assert face_edges == (0, 1, 3, 21, 22, 23)
    assert all(first[e] in (1, 2) for e in face_edges)
    assert all(v not in region for _, v in ports)
    cut = {e for e, (u, v) in enumerate(edges) if (u in region) != (v in region)}
    old_defects = set(n.defects(first, rotation, path, ports, edges))
    assert len(cut) == 6 and len(cut & old_defects) == 2
    assert all(first[e] == 3 for e in cut)
    current, costs, port_changes = first, [len(old_defects)], []
    commands = [((1, 2), face_edges),
                ((1, 3), (3, 4, 8, 24, 32, 34, 37, 48, 49, 50, 53, 55))]
    for pair, component in commands:
        assert component in n.current_components(current, edges, ports, pair)
        current = n.switched(current, pair, component)
        costs.append(len(n.defects(current, rotation, path, ports, edges)))
        port_changes.append([e - len(edges) for e in component if e >= len(edges)])
    assert costs == [22, 24, 27] and port_changes == [[], [2, 4]]
    layout = n.expanded_layout(path, ports)
    rebuilt, vertices = n.insert(rotation, path, ports, layout)
    assert rebuilt == larger
    n.check_patch_colourings(first, current, rotation, larger, path,
                            ports, edges, vertices, layout)
    assert current[-6:] in n.words()[1]
    sources = [source, Path(__file__).resolve(),
               LEAN / 'KempePassiveCut.lean', LEAN / 'L0FacialPreparation.lean',
               LEAN / 'KempePassiveCutAudit.lean',
               LEAN / 'KempeDefectCutLawNative.lean',
               LEAN / 'KempeDefectFaceBalanceNative.lean']
    return {
        'scope': 'Uniform passive-cut phase, minimum-cut constraint, and literal hexagonal preparation with compatible rim reconstruction.',
        'exterior_vertices': len(retained), 'internal_edges': len(edges), 'ports': len(ports),
        'native_endpoint_face_counts': chart_result['endpoint_face_counts'],
        'native_endpoint_vertex_connectivity': chart_result['endpoint_vertex_connectivity'],
        'complete_incidence_cyclic_stars_and_face_match_Lean': True,
        'program_checked_absolute_minimum': {
            'minimum_defects': minimum_check['minimum_defect'],
            'minimum_fields': minimum_check['minimum_fields'],
            'complete_fields': minimum_check['complete_labelled_fields'],
            'input_is_a_minimum': True,
            'all_current_phases_from_minima_avoid_rim_coclosure': True,
            'minimality_is_not_a_Lean_claim': True},
        'passive_cut': {'cut_size': len(cut), 'old_defects': len(cut & old_defects),
                        'defect_change': len(cut) - 2 * len(cut & old_defects)},
        'physical_component_switches': 2,
        'port_changes': port_changes, 'defect_costs': costs,
        'initial_word': list(first[-6:]), 'terminal_word': list(current[-6:]),
        'literal_smaller_and_larger_colourings_checked': True,
        'global_L0_proved': False, 'global_L0_refuted': False,
        'catalogue_entries_removed': 0, 'original_certificate_dependencies_removed': 0,
        'sha256': {str(p.relative_to(REPO)): hashlib.sha256(p.read_bytes()).hexdigest()
                   for p in sources}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    result = replay()
    if args.check:
        saved = json.loads((HERE / 'kempe-passive-cut-measurements.json').read_text())
        assert result == saved['program_result']
        print('Passive cut: source geometry, global-minimum program check, closed preparation, actual open switch and literal reconstruction passed.')
    else:
        print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
