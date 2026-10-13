#!/usr/bin/env python3
"""Replay a native obstruction to two restricted L0 repair plans.

The smaller colouring has three Hamiltonian colour-pair factors. Its
boundary-fixed closed orbit is a singleton and no current pair phase enters
the rim co-closure. Six palette fields form a closed invariant for phases
whose result still extends the smaller path. None can take a final phase to
the rim. A literal two-switch repair passes through a field extending
neither patch. This is a program check, not a Lean or L0 refutation.
"""
from __future__ import annotations

import argparse
from collections import Counter
from itertools import permutations
import json
from pathlib import Path

import networkx as nx

from check_l0_defect_selector import (
    PAIRS, check_patch_colourings, class_check, current_components, data,
    defects, edge, expanded_layout, insert, old_path_field, ordered_ports,
    outside_field, proper, rim_coclosure, switched, words,
)

HERE = Path(__file__).resolve().parent


def hamiltonian_factors(rotation, field):
    """Walk each actual two-factor on the complete smaller graph."""
    cycles = []
    for pair in PAIRS:
        rows = {v: sorted(w for w in ws if field[edge(v, w)] in pair)
                for v, ws in rotation.items()}
        assert all(len(ws) == 2 for ws in rows.values())
        start = min(rows)
        previous, current, order = start, rows[start][0], [start]
        while current != start:
            assert current not in order
            order.append(current)
            following, = (w for w in rows[current] if w != previous)
            previous, current = current, following
        assert len(order) == len(rotation) and len(order) % 2 == 0
        cycles.append(order)
    return cycles


def pair_phases(field, edges, ports, incidence):
    for pair in PAIRS:
        parts = current_components(field, edges, ports, pair)
        assert len(parts) == 2
        assert all(sum(e >= len(edges) for e in part) == 2 for part in parts)
        assert set().union(*(set(p) for p in parts)) == {
            e for e, c in enumerate(field) if c in pair}
        for mask in range(4):
            chosen = tuple(e for j, part in enumerate(parts) if mask >> j & 1 for e in part)
            result = switched(field, pair, chosen)
            assert all({result[e] for e in row} == {1, 2, 3}
                       for row in incidence.values())
            yield pair, chosen, result


def replay(fixture):
    rotation = {int(v): list(ws) for v, ws in fixture['smaller_rotation'].items()}
    expected = {int(v): list(ws) for v, ws in fixture['larger_rotation'].items()}
    path = tuple(fixture['path'])
    ports = [tuple(p) for p in fixture['ports']]
    assert ordered_ports(rotation, path) == ports
    assert [path.index(v) for v, _ in ports] == [0, 2, 3, 3, 1, 0]
    layout = expanded_layout(path, ports)
    assert layout == (8, [0, 2, 3, 4, 6, 7], {1: 5, 5: 1})
    larger, vertices = insert(rotation, path, ports, layout)
    assert larger == expected
    geometry = []
    for r in (rotation, larger):
        graph, faces, labels = class_check(r)
        assert nx.node_connectivity(graph) == 3
        assert all(len({v for v, _ in f}) == len(f) for f in faces)
        counts = Counter(map(len, faces))
        assert set(counts) <= {5, 6} and counts[5] == 12
        geometry.append({'vertices': len(r), 'face_counts': dict(sorted(counts.items())),
                         'vertex_connectivity': 3})
        if r is rotation:
            sectors = [labels[p] for p in ports]
            assert len(set(sectors)) == 6
            assert len(faces[sectors[0]]) == len(faces[sectors[3]]) == 5
    retained, edges, incidence, _ = data(rotation, path, ports)
    assert (len(retained), len(edges)) == (42, 60)
    small, accepted = words()
    parity, winning = rim_coclosure(accepted)
    assert (len(small), len(accepted), len(parity), len(winning)) == (48, 75, 183, 87)
    initial = tuple(fixture['initial_field'])
    assert len(initial) == 66
    assert all({initial[e] for e in row} == {1, 2, 3} for row in incidence.values())
    assert initial[-6:] in small and initial[-6:] not in winning
    smaller_field = outside_field(edges, ports, initial)
    smaller_field.update(old_path_field(path, ports, initial[-6:]))
    assert set(smaller_field) == {edge(v, w) for v, ws in rotation.items() for w in ws}
    assert proper(rotation, smaller_field)
    factors = hamiltonian_factors(rotation, smaller_field)

    palette = {tuple(p[c - 1] for c in initial) for p in permutations((1, 2, 3))}
    assert len(palette) == 6
    count, same_guard = 0, 0
    for field in sorted(palette):
        assert field[-6:] in small and field[-6:] not in winning
        for pair, selected, result in pair_phases(field, edges, ports, incidence):
            assert result[-6:] not in accepted and result[-6:] not in winning
            if result[-6:] in small:
                assert result in palette
                same_guard += 1
            count += 1
    assert (count, same_guard) == (72, 36)
    # An arbitrary finite sequence staying in S remains in this six-field
    # invariant. The same exhaustive outgoing check excludes a final A phase.
    actual, costs, path_guards, rim_guards, changes = initial, [], [], [], []
    for command in fixture['repair']:
        costs.append(len(defects(actual, rotation, path, ports, edges)))
        path_guards.append(actual[-6:] in small)
        rim_guards.append(actual[-6:] in accepted)
        pair = tuple(command['pair'])
        selected = tuple(command['component_edge_indices'])
        assert selected in current_components(actual, edges, ports, pair)
        changes.append([e - len(edges) for e in selected if e >= len(edges)])
        actual = switched(actual, pair, selected)
        assert all({actual[e] for e in row} == {1, 2, 3} for row in incidence.values())
    costs.append(len(defects(actual, rotation, path, ports, edges)))
    path_guards.append(actual[-6:] in small)
    rim_guards.append(actual[-6:] in accepted)
    assert len(fixture['repair']) == 2 and actual == tuple(fixture['terminal_field'])
    assert costs == [36, 33, 32]
    assert path_guards == [True, False, False] and rim_guards == [False, False, True]
    assert changes == [[3, 5], [0, 2]]
    check_patch_colourings(initial, actual, rotation, larger, path,
                          ports, edges, vertices, layout)
    return {'classification': 'FINITE_PROGRAM_HAMILTONIAN_SELECTOR_OBSTRUCTION',
        'scope': 'Three Hamiltonian factors do not guarantee closed preparation plus one phase; an S-guarded prefix cannot repair here.',
        'endpoint_geometry': geometry, 'exterior_vertices': len(retained),
        'exterior_internal_edges': len(edges), 'ordered_ports': 6,
        'Hamiltonian_factor_lengths': [len(c) for c in factors],
        'boundary_fixed_closed_orbit_fields': 1,
        'initial_current_union_phases': 12,
        'palette_invariant_fields': 6, 'all_palette_current_union_phases': count,
        'palette_phases_preserving_S': same_guard,
        'all_phase_outputs_avoid_rim_coclosure': True,
        'all_S_preserving_phase_outputs_retained_in_palette': True,
        'ordinary_repair_switches': 2, 'repair_port_ends': changes,
        'repair_defect_costs': costs, 'path_guard_history': path_guards,
        'rim_guard_history': rim_guards,
        'literal_smaller_and_larger_colourings_checked': True,
        'input_is_not_classwise_minimum': True,
        'global_L0_refuted': False, 'global_minimum_orbit_selector_refuted': False,
        'kernel_result_claimed': False, 'catalogue_entries_removed': 0,
        'original_certificate_dependencies_removed': 0}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    result = replay(json.loads((HERE / 'l0-hamiltonian-input.json').read_text()))
    # JSON round-trip converts the integer face-count keys into file keys.
    result = json.loads(json.dumps(result))
    if args.check:
        assert result == json.loads((HERE / 'l0-hamiltonian-replay.json').read_text())
        print('Native Hamiltonian selector obstruction: complete phases, guarded-history invariant, and two actual reconstructions passed.')
    else:
        print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
