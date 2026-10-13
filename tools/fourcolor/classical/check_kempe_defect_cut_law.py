#!/usr/bin/env python3
"""Check the literal source of the small Lean Kempe cut-law consumer.

This links its complete incidence, cyclic stars and input field to the
existing native L0 fixture. Geometry is checked by this program; the Lean
theorems prove the physical incidence switches and exact cut accounting.
No enumeration or generic repair theorem is claimed by this replay.
"""
from __future__ import annotations

import argparse
import ast
from collections import Counter
import hashlib
import json
from pathlib import Path
import re

import networkx as nx

import check_l0_defect_selector as native

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
LEAN = REPO / 'lean/mettapedia/Mettapedia/GraphTheory/FourColor'


def vector(text, name):
    found = re.search(r'^def ' + re.escape(name) + r' :[^\n]* :=\n  (!\[[^\n]*\])$',
                      text, re.MULTILINE)
    assert found is not None, name
    return ast.literal_eval(found.group(1).replace('!', ''))


def replay():
    fixture_path = HERE / 'l0-defect-selector-input.json'
    fixture = json.loads(fixture_path.read_text())
    rotation = {int(v): ws for v, ws in fixture['smaller_rotation'].items()}
    larger = {int(v): ws for v, ws in fixture['larger_rotation'].items()}
    path, ports = fixture['path'], [tuple(p) for p in fixture['ports']]
    assert native.ordered_ports(rotation, path) == ports
    retained, edges, _, _ = native.data(rotation, path, ports)
    lookup = {v: i for i, v in enumerate(retained)}
    ends = [(lookup[u], lookup[v]) for u, v in edges]
    incidence = [set(e) for e in ends] + [{lookup[v]} for _, v in ports]
    edge_id = {e: i for i, e in enumerate(edges)}
    port_id = {p: len(edges) + i for i, p in enumerate(ports)}
    stars = [[port_id[w, v] if w in path else edge_id[native.edge(v, w)]
              for w in rotation[v]] for v in retained]
    text = (LEAN / 'KempeDefectCutLawNative.lean').read_text()
    assert vector(text, 'inc') == incidence
    assert vector(text, 'ends') == ends
    assert vector(text, 'star') == stars
    initial = tuple(vector(text, 'assignment'))
    assert len(initial) == len(edges) + len(ports) == 57
    assert all({initial[e] for e in row} == {0, 1, 2} for row in stars)
    current = tuple(c + 1 for c in initial)
    small, accepted = native.words()
    assert current[-6:] in small
    old = native.outside_field(edges, ports, current)
    old.update(native.old_path_field(path, ports, current[-6:]))
    assert native.proper(rotation, old)
    counts, budgets = [], []
    commands = [((2, 3), (10, 11, 51, 52)),
                ((1, 2), (9, 11, 13, 25, 28, 39, 40, 42, 43, 44, 45, 47, 48, 50))]
    for pair, component in commands:
        assert component in native.current_components(current, edges, ports, pair)
        defects = set(native.defects(current, rotation, path, ports, edges))
        signs = [sum(current[row[i]] > current[row[j]]
                     for i in range(3) for j in range(i + 1, 3)) % 2
                 for row in stars]
        assert {i for i, (u, v) in enumerate(ends) if signs[u] == signs[v]} == defects
        counts.append(len(defects))
        touched = {v for e in component for v in incidence[e]}
        cut = {i for i, (u, v) in enumerate(ends) if (u in touched) != (v in touched)}
        assert all(current[e] == 6 - sum(pair) for e in cut)
        following = native.switched(current, pair, component)
        after_defects = set(native.defects(following, rotation, path, ports, edges))
        delta = len(cut) - 2 * len(cut & defects)
        assert len(after_defects) - len(defects) == delta
        budgets.append({'cut_edges': len(cut), 'cut_defects': len(cut & defects),
                        'defect_change': delta, 'closed_component': max(component) < len(edges)})
        assert all({following[e] for e in row} == {1, 2, 3} for row in stars)
        current = following
    counts.append(len(native.defects(current, rotation, path, ports, edges)))
    assert counts == [27, 28, 26] and budgets[1]['closed_component']
    face_counts = []
    for r in (rotation, larger):
        graph, faces, _ = native.class_check(r)
        assert nx.node_connectivity(graph) == 3
        fs = Counter(map(len, faces))
        assert set(fs) <= {5, 6} and fs[5] == 12
        face_counts.append({str(k): v for k, v in sorted(fs.items())})
    return {'scope': 'Literal source bridge for a uniform cut law and two physical switches.',
            'vertices': len(retained), 'internal_edges': len(edges), 'ordered_ports': len(ports),
            'endpoint_face_counts': face_counts, 'endpoint_vertex_connectivity': [3, 3],
            'complete_incidence_and_cyclic_stars_match_Lean': True,
            'proper_smaller_map_input_reconstructed': True,
            'defect_costs': counts, 'cut_budgets': budgets,
            'terminal_boundary_extends_rim': current[-6:] in accepted,
            'general_L0_selector_proved': False,
            'sha256': {str(p.relative_to(REPO)): hashlib.sha256(p.read_bytes()).hexdigest()
                       for p in (fixture_path, LEAN / 'KempeDefectCutLaw.lean',
                                 LEAN / 'KempeDefectCutLawNative.lean',
                                 LEAN / 'KempeDefectCutLawAudit.lean', Path(__file__).resolve())}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    result = replay()
    if args.check:
        saved = json.loads((HERE / 'kempe-defect-cut-law-measurements.json').read_text())
        assert result == saved['program_result']
        print('Kempe cut law: literal incidence, cyclic stars, physical switches, exact budgets, and native endpoint geometry passed.')
    else:
        print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
