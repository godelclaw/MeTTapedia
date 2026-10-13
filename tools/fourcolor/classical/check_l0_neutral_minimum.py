#!/usr/bin/env python3
"""Replay an obstruction to minimizing the joint defect-cycle count.

The complete native exterior has two palette orbits of minimum fields.
Selecting the orbit with fewer joint dual cycles defeats unlimited closed
preparation followed by one current phase. An open neutral exchange and
one further component switch reconstruct the larger map. This is a finite
program check, not a Lean certificate or a refutation of global L0 repair.
"""
from __future__ import annotations

import argparse
from collections import Counter, deque
import hashlib
from itertools import permutations
import json
from pathlib import Path

import networkx as nx

import check_l0_defect_selector as native

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]


def joint_rank(ns, edges, labels):
    dual = nx.MultiGraph()
    for e in ns:
        u, v = edges[e]
        dual.add_edge(labels[u, v], labels[v, u], key=e)
    return (dual.number_of_edges() - dual.number_of_nodes()
            + nx.number_connected_components(dual))


def orbit(initial, states, edges, ports, closed_only=False):
    found, queue = {initial}, deque([initial])
    while queue:
        current = queue.popleft()
        for pair in native.PAIRS:
            for part in native.current_components(current, edges, ports, pair):
                if closed_only and max(part) >= len(edges):
                    continue
                following = native.switched(current, pair, part)
                assert following in states
                if closed_only:
                    assert following[-6:] == initial[-6:]
                if following not in found:
                    found.add(following)
                    queue.append(following)
    return found


def replay(fixture):
    rotation = {int(v): list(ws) for v, ws in fixture['smaller_rotation'].items()}
    larger = {int(v): list(ws) for v, ws in fixture['larger_rotation'].items()}
    path, ports = fixture['path'], [tuple(p) for p in fixture['ports']]
    assert native.ordered_ports(rotation, path) == ports
    assert [path.index(v) for v, _ in ports] == [0, 2, 3, 3, 1, 0]
    layout = native.expanded_layout(path, ports)
    actual_larger, vertices = native.insert(rotation, path, ports, layout)
    assert actual_larger == larger
    geometry = []
    for r in (rotation, larger):
        graph, faces, _ = native.class_check(r)
        counts = Counter(map(len, faces))
        assert set(counts) <= {5, 6} and counts[5] == 12
        assert nx.node_connectivity(graph) == 3
        geometry.append({'vertices': len(r), 'face_counts': dict(counts),
                         'vertex_connectivity': 3})
    retained, edges, incidence, fixed = native.data(rotation, path, ports)
    canonical = native.enumerate_fields(incidence, fixed, len(edges) + 6)
    states = {tuple(p[c - 1] for c in s) for s in canonical
              for p in permutations((1, 2, 3))}
    assert len(states) == 6 * len(canonical) == 3654
    assert all({s[e] for e in row} == {1, 2, 3}
               for s in states for row in incidence.values())
    faces, labels, outer = native.open_geometry(rotation, retained, ports)
    small, accepted = native.words()
    _, winning = native.rim_coclosure(accepted)
    initial = tuple(fixture['initial_field'])
    assert initial in states and initial[-6:] in small
    assert orbit(initial, states, edges, ports) == states
    masks = {s: set(native.defects(s, rotation, path, ports, edges)) for s in states}
    minimum = min(map(len, masks.values()))
    minima = {s for s in states if len(masks[s]) == minimum}
    ranks = {s: joint_rank(masks[s], edges, labels) for s in minima}
    lowest_rank = min(ranks.values())
    selected = {s for s in minima if ranks[s] == lowest_rank}
    assert minimum == 21 and len(minima) == 12
    assert Counter(ranks.values()) == {7: 6, 8: 6}
    assert len(selected) == 6 and initial in selected
    for s in minima:
        _, colour_ranks = native.defect_topology(s, masks[s], edges, faces, labels, outer)
        assert colour_ranks == [0, 0, 0]
    closed_sizes, phase_counts = set(), set()
    for s in selected:
        closed = orbit(s, states, edges, ports, closed_only=True)
        closed_sizes.add(len(closed))
        phase_counts.add(native.check_bad_phases(closed, states, edges, ports, winning))
    assert closed_sizes == {51} and phase_counts == {1508}
    costs, cycle_ranks, shore_counts, words = [], [], [], []
    shore = {e for e, (u, v) in enumerate(edges)
             if outer in (labels[u, v], labels[v, u])}
    current = initial
    for command in fixture['repair']:
        ns = masks[current]
        costs.append(len(ns)); cycle_ranks.append(joint_rank(ns, edges, labels))
        shore_counts.append(len(ns & shore)); words.append(current[-6:])
        pair, part = tuple(command['pair']), tuple(command['component_edge_indices'])
        assert part in native.current_components(current, edges, ports, pair)
        current = native.switched(current, pair, part)
        assert current in states
    ns = masks[current]
    costs.append(len(ns)); cycle_ranks.append(joint_rank(ns, edges, labels))
    shore_counts.append(len(ns & shore)); words.append(current[-6:])
    assert current == tuple(fixture['terminal_field']) and current[-6:] in accepted
    assert costs == [21, 21, 24]
    assert cycle_ranks[:2] == [7, 8] and shore_counts[:2] == [6, 8]
    native.check_patch_colourings(initial, current, rotation, larger, path,
                                 ports, edges, vertices, layout)
    return {'classification': 'FINITE_PROGRAM_MINIMUM_JOINT_CYCLE_SELECTOR_OBSTRUCTION',
            'scope': 'Minimum total defects followed by minimum joint cycle rank does not supply closed preparation plus one finishing phase.',
            'endpoint_geometry': geometry, 'exterior_vertices': len(retained),
            'internal_edges': len(edges), 'ordered_ports': len(ports),
            'complete_fields': len(states), 'physical_classes': 1,
            'minimum_defects': minimum, 'minimum_fields': len(minima),
            'joint_cycle_ranks_of_minima': {'7': 6, '8': 6},
            'all_minima_have_three_monochromatic_forests': True,
            'selected_fields': len(selected), 'closed_orbit_fields_per_selected': 51,
            'all_current_union_phases_per_closed_orbit': 1508,
            'all_selected_closed_preparations_then_phases_miss_W': True,
            'actual_component_repair_defects': costs,
            'actual_component_repair_joint_cycle_ranks': cycle_ranks,
            'actual_component_repair_shore_defects': shore_counts,
            'actual_component_repair_words': words,
            'literal_smaller_and_larger_colourings_checked': True,
            'global_L0_refuted': False, 'kernel_result_claimed': False,
            'catalogue_entries_removed': 0, 'original_certificate_dependencies_removed': 0,
            'sha256': {str(p.relative_to(REPO)): hashlib.sha256(p.read_bytes()).hexdigest()
                       for p in (HERE / 'l0-neutral-minimum-input.json',
                                 Path(__file__).resolve(),
                                 HERE / 'check_l0_defect_selector.py')}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    result = replay(json.loads((HERE / 'l0-neutral-minimum-input.json').read_text()))
    result = json.loads(json.dumps(result))
    if args.check:
        assert result == json.loads((HERE / 'l0-neutral-minimum-replay.json').read_text())
        print('Native minimum joint-cycle selector obstruction and neutral two-switch reconstruction passed.')
    else:
        print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
