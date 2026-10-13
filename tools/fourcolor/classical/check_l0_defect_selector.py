#!/usr/bin/env python3
"""Replay native fullerene obstructions to two proposed L0 selectors.

Every globally minimum exterior field remains outside the abstract rim
co-closure after every current colour-pair phase.  A supplied minimum is a
proper smaller-map input and has a two-switch repair.  This refutes that
selector. Another input rejects unlimited boundary-fixed preparation before
an escape phase. The L0 repair contract is not refuted. The check is a finite
program result, not a Lean reachability certificate.
"""
from __future__ import annotations

import argparse
from collections import Counter, deque
from functools import lru_cache
from itertools import combinations, permutations, product
import json
from pathlib import Path

import networkx as nx

from check_branched_constructor_repair import (
    class_check, data, edge, enumerate_fields, expanded_layout, extension,
    insert, old_path_field, ordered_ports, outside_field, proper,
)
from check_fullerene_l0_contract import words
from check_joint_web_observer import components

HERE = Path(__file__).resolve().parent
PAIRS = ((1, 2), (1, 3), (2, 3))


@lru_cache(None)
def matchings(active):
    if not active:
        return ((),)
    return tuple(((active[0], active[j]),) + inner + outer
                 for j in range(1, len(active), 2)
                 for inner in matchings(active[1:j])
                 for outer in matchings(active[j + 1:]))


def boundary_phase(word, pair, matching):
    for mask in range(1 << len(matching)):
        chosen = {v for j, ends in enumerate(matching) if mask >> j & 1 for v in ends}
        yield tuple(sum(pair) - c if p in chosen else c for p, c in enumerate(word))


def rim_coclosure(accepted):
    parity = {w for w in product((1, 2, 3), repeat=6)
              if all(w.count(c) % 2 == 0 for c in (1, 2, 3))}
    winning = set(accepted)
    while True:
        added = {w for w in parity - winning if any(
            all(any(t in winning for t in boundary_phase(w, pair, matching))
                for matching in matchings(tuple(p for p, c in enumerate(w) if c in pair)))
            for pair in PAIRS)}
        if not added:
            return parity, winning
        winning |= added


def open_geometry(rotation, retained, ports):
    leaf = {tuple(p): max(rotation) + 1 + i for i, p in enumerate(ports)}
    opened = {v: [w if w in retained else leaf[w, v] for w in rotation[v]]
              for v in retained}
    opened.update({leaf[tuple(p)]: [p[1]] for p in ports})
    seen, faces, labels = set(), [], {}
    for v in sorted(opened):
        for w in opened[v]:
            if (v, w) in seen:
                continue
            dart, face = (v, w), []
            while dart not in seen:
                seen.add(dart)
                labels[dart] = len(faces)
                face.append(dart)
                a, b = dart
                dart = b, opened[b][(opened[b].index(a) + 1) % len(opened[b])]
            assert dart == face[0]
            faces.append(face)
    exterior = nx.Graph((v, w) for v, ws in opened.items() for w in ws)
    assert nx.is_connected(exterior)
    assert len(opened) - exterior.number_of_edges() + len(faces) == 2
    outer = {labels[(v, leaf[a, v])] for a, v in ports}
    assert len(outer) == 1
    return faces, labels, outer.pop()


def defects(state, rotation, path, ports, edges):
    field = outside_field(edges, ports, state)
    retained = set(rotation) - set(path)
    signs = {}
    for v in retained:
        colors = [field[edge(v, w)] for w in rotation[v]]
        assert set(colors) == {1, 2, 3}
        signs[v] = sum(colors[i] > colors[j] for i in range(3) for j in range(i + 1, 3)) % 2
    found = []
    for e, (u, v) in enumerate(edges):
        a, b = rotation[u].index(v), rotation[v].index(u)
        facial = (field[edge(u, rotation[u][(a - 1) % 3])]
                  != field[edge(v, rotation[v][(b + 1) % 3])])
        assert facial == (signs[u] == signs[v])
        if facial:
            found.append(e)
    return tuple(found)


def current_components(state, edges, ports, pair):
    kept = dict(zip(edges, state))
    legs = {p: (v, state[len(edges) + p]) for p, (_, v) in enumerate(ports)}
    lookup = {e: i for i, e in enumerate(edges)}
    return [tuple(sorted([lookup[tuple(e)] for e in part['edges']]
                         + [len(edges) + p for p in part['ports']]))
            for part in components((kept, legs), pair)]


def switched(state, pair, chosen):
    chosen = set(chosen)
    return tuple(sum(pair) - c if e in chosen else c for e, c in enumerate(state))


def check_bad_phases(selected, states, edges, ports, winning):
    phases = 0
    for state in selected:
        assert state[-6:] not in winning
        for pair in PAIRS:
            parts = current_components(state, edges, ports, pair)
            for mask in range(1 << len(parts)):
                chosen = tuple(e for j, part in enumerate(parts) if mask >> j & 1 for e in part)
                following = switched(state, pair, chosen)
                assert following in states and following[-6:] not in winning
                phases += 1
    return phases


def replay_history(initial, commands, states, edges, ports):
    actual, port_changes = initial, []
    for command in commands:
        pair = tuple(command['pair'])
        selected = tuple(command['component_edge_indices'])
        assert selected in current_components(actual, edges, ports, pair)
        actual = switched(actual, pair, selected)
        assert actual in states
        port_changes.append([e - len(edges) for e in selected if e >= len(edges)])
    return actual, port_changes


def check_patch_colourings(initial, terminal, rotation, larger, path, ports, edges, vertices, layout):
    source = outside_field(edges, ports, initial)
    old = old_path_field(path, ports, initial[-6:])
    assert old is not None
    source.update(old)
    assert set(source) == {edge(v, w) for v, ws in rotation.items() for w in ws}
    assert proper(rotation, source)
    size, positions, chords = layout
    witness = extension(terminal[-6:], tuple(positions), tuple(sorted(chords.items())), size)
    assert witness is not None
    cycle, rungs = witness
    target = dict(zip(edges, terminal))
    target.update({edge(vertices[positions[p]], w): terminal[len(edges) + p]
                   for p, (_, w) in enumerate(ports)})
    target.update({edge(v, vertices[(i + 1) % size]): cycle[i] for i, v in enumerate(vertices)})
    target.update({edge(vertices[i], vertices[chords[i]]): color for i, color in rungs.items()})
    assert set(target) == {edge(v, w) for v, ws in larger.items() for w in ws}
    assert proper(larger, target)


def closed_preparation(fixture, states, small, winning, edges, ports,
                       rotation, larger, path, vertices, layout):
    initial = tuple(fixture['initial_field'])
    assert initial in states and initial[-6:] in small
    found, queue = {initial}, deque([initial])
    while queue:
        state = queue.popleft()
        for pair in PAIRS:
            for part in current_components(state, edges, ports, pair):
                if any(e >= len(edges) for e in part):
                    continue
                following = switched(state, pair, part)
                assert following in states and following[-6:] == initial[-6:]
                if following not in found:
                    found.add(following)
                    queue.append(following)
    # Every closed component was considered at every reached current field.
    # Unions of components are generated by their successive single switches.
    assert len(found) == 16
    profiles = set()
    for state in found:
        profiles.add(tuple(tuple(sorted(tuple(e - len(edges) for e in part if e >= len(edges))
                                       for part in current_components(state, edges, ports, pair)
                                       if any(e >= len(edges) for e in part)))
                           for pair in PAIRS))
    assert len(profiles) == 5
    phases = check_bad_phases(found, states, edges, ports, winning)
    assert phases == 376
    terminal, changed = replay_history(initial, fixture['repair'], states, edges, ports)
    assert terminal == tuple(fixture['terminal_field'])
    assert changed == [[0, 1], [2, 3]]
    check_patch_colourings(initial, terminal, rotation, larger, path,
                          ports, edges, vertices, layout)
    return {'boundary_word': list(initial[-6:]), 'complete_closed_orbit_fields': len(found),
            'joint_port_profiles': len(profiles),
            'all_closed_preparation_then_current_phases_outside_rim_coclosure': True,
            'actual_component_union_phases_checked': phases,
            'ordinary_repair_switches': len(fixture['repair']),
            'ordinary_repair_port_changes': changed,
            'literal_smaller_and_larger_colourings_checked': True}


def defect_topology(state, ns, edges, faces, labels, outer):
    edge_id = {e: i for i, e in enumerate(edges)}
    crossing = 0
    for j, face in enumerate(faces):
        if j == outer or len(face) == 5:
            continue
        assert len(face) == 6
        legs = {c: [] for c in (1, 2, 3)}
        for k, (u, v) in enumerate(face):
            e = edge_id[edge(u, v)]
            if e in ns:
                legs[state[e]].append(k)
        assert all(len(xs) in (0, 2) for xs in legs.values())
        for a, b in PAIRS:
            if legs[a] and legs[b]:
                x, y = legs[a]
                z, t = legs[b]
                crossing += (x < z < y) != (x < t < y)
    ranks = []
    for color in (1, 2, 3):
        dual = nx.MultiGraph()
        for e in ns:
            if state[e] == color:
                u, v = edges[e]
                dual.add_edge(labels[u, v], labels[v, u])
        ranks.append(dual.number_of_edges() - dual.number_of_nodes()
                     + nx.number_connected_components(dual))
    return crossing, ranks


def replay(fixture):
    rotation = {int(v): list(ws) for v, ws in fixture['smaller_rotation'].items()}
    expected = {int(v): list(ws) for v, ws in fixture['larger_rotation'].items()}
    path = fixture['path']
    ports = [tuple(p) for p in fixture['ports']]
    assert ordered_ports(rotation, path) == ports
    assert [path.index(v) for v, _ in ports] == [0, 2, 3, 3, 1, 0]
    layout = expanded_layout(path, ports)
    assert layout == (8, [0, 2, 3, 4, 6, 7], {1: 5, 5: 1})
    larger, vertices = insert(rotation, path, ports, layout)
    assert larger == expected
    counts, connectivity = [], []
    for r in (rotation, larger):
        graph, fs, _ = class_check(r)
        assert nx.node_connectivity(graph) == 3
        assert all(len({v for v, _ in face}) == len(face) for face in fs)
        count = Counter(map(len, fs))
        assert set(count) <= {5, 6} and count[5] == 12
        counts.append({str(k): v for k, v in sorted(count.items())})
        connectivity.append(3)
    retained, edges, incidence, fixed = data(rotation, path, ports)
    normalized = enumerate_fields(incidence, fixed, len(edges) + 6)
    states = {tuple(p[c - 1] for c in state)
              for state in normalized for p in permutations((1, 2, 3))}
    assert len(states) == 6 * len(normalized) == 3360
    small, accepted = words()
    parity, winning = rim_coclosure(accepted)
    assert (len(small), len(accepted), len(parity), len(winning)) == (48, 75, 183, 87)
    fields = {state: defects(state, rotation, path, ports, edges) for state in states}
    minimum = min(map(len, fields.values()))
    minimizers = sorted(s for s in states if len(fields[s]) == minimum)
    assert minimum == 22 and len(minimizers) == 6
    initial = tuple(fixture['initial_field'])
    assert initial in minimizers
    assert set(minimizers) == {tuple(p[c - 1] for c in initial) for p in permutations((1, 2, 3))}
    faces, labels, outer = open_geometry(rotation, retained, ports)
    assert Counter(len(f) for j, f in enumerate(faces) if j != outer) == {5: 10, 6: 6}
    for state in minimizers:
        assert state[-6:] in small and state[-6:] not in winning
        assert defect_topology(state, set(fields[state]), edges, faces, labels, outer) == (0, [0, 0, 0])
    phases = check_bad_phases(minimizers, states, edges, ports, winning)
    actual, costs = initial, [minimum]
    for command in fixture['repair']:
        pair = tuple(command['pair'])
        selected = tuple(command['component_edge_indices'])
        assert selected in current_components(actual, edges, ports, pair)
        actual = switched(actual, pair, selected)
        assert actual in states
        costs.append(len(fields[actual]))
    assert costs == [22, 23, 26]
    assert actual == tuple(fixture['terminal_field']) and actual[-6:] in accepted
    check_patch_colourings(initial, actual, rotation, larger, path, ports, edges, vertices, layout)
    preparation = closed_preparation(fixture['closed_preparation'], states, small, winning,
                                     edges, ports, rotation, larger, path, vertices, layout)
    return {'classification': 'FINITE_PROGRAM_SELECTOR_OBSTRUCTION',
            'scope': 'Minimum-defect and boundary-fixed preparation selectors are refuted; eventual L0 repair is not refuted.',
            'smaller_vertices': len(rotation), 'larger_vertices': len(larger),
            'exterior_vertices': len(retained), 'exterior_internal_edges': len(edges),
            'endpoint_face_counts': counts, 'endpoint_vertex_connectivity': connectivity,
            'complete_normalized_fields': len(normalized),
            'complete_labelled_fields': len(states), 'minimum_defect': minimum,
            'minimum_fields': len(minimizers), 'all_minima_admit_smaller': True,
            'all_minima_have_acyclic_defect_duals': True,
            'all_minima_have_no_hexagonal_defect_crossings': True,
            'all_minimum_current_phases_outside_rim_coclosure': True,
            'actual_component_union_phases_checked': phases,
            'ordinary_repair_switches': len(fixture['repair']), 'repair_defect_costs': costs,
            'literal_smaller_and_larger_colourings_checked': True,
            'closed_preparation_obstruction': preparation,
            'global_L0_refuted': False, 'kernel_result_claimed': False,
            'catalogue_entries_removed': 0, 'original_certificate_dependencies_removed': 0,
            'related_primary_source': 'https://tgt.ynu.ac.jp/ozeki/2019Ozeki.pdf'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    fixture = json.loads((HERE / 'l0-defect-selector-input.json').read_text())
    result = replay(fixture)
    if args.check:
        assert result == json.loads((HERE / 'l0-defect-selector-replay.json').read_text())
        print('Native L0 selector obstructions: complete fields, minimum phases, closed preparation, and both actual reconstructions passed.')
    else:
        print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
