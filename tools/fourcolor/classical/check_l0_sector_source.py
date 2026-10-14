"""Replay face-sector interpretation and two-ring hypothesis failures.

The source is the preserved native 40/44 exterior. Rotations determine its
dual disc, marked sectors and literal larger pentagons. Two complete fields
are read from the already checked unrestricted repair. No colouring orbit
or additional graph census is enumerated.
"""
from collections import deque
from pathlib import Path
import argparse
import hashlib
import json
import re

import check_l0_facial_history_obstruction as native

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
LEAN = REPO/'lean/mettapedia/Mettapedia/GraphTheory/FourColor'


def replay():
    old_receipt = native.replay()
    source = HERE/'l0-neutral-minimum-input.json'
    case = json.loads(source.read_text())
    old = {int(v): ws for v, ws in case['smaller_rotation'].items()}
    new = {int(v): ws for v, ws in case['larger_rotation'].items()}
    path = case['path']
    ports = case['ports']
    retained = sorted(set(old)-set(path))
    edges = sorted({native.edge(u, v) for u in retained for v in old[u] if v in retained})
    faces = native.facewalk(old)
    dart_face = {d: i for i, face in enumerate(faces) for d in face}
    dual_edges = [(dart_face[u, v], dart_face[v, u]) for u, v in edges+list(map(tuple, ports))]
    adj = {i: set() for i in range(len(faces))}
    edge_index = {}
    for e, (u, v) in enumerate(dual_edges):
        assert u != v and native.edge(u, v) not in edge_index
        adj[u].add(v); adj[v].add(u)
        edge_index[native.edge(u, v)] = e
    boundary = [dart_face[u, v] for u, v in ports]
    assert len(set(boundary)) == 6
    assert all(set(dual_edges[len(edges)+p]) == {boundary[p], boundary[(p+1)%6]} for p in range(6))
    chords = [(dart_face[u, v], dart_face[v, u]) for u, v in zip(path, path[1:])]
    assert {native.edge(u, v) for u, v in chords} == {
        native.edge(boundary[1], boundary[5]), native.edge(boundary[1], boundary[4]),
        native.edge(boundary[2], boundary[4])}
    triangles = [sorted({dart_face[u, v] for v in old[u]}) for u in retained]
    assert all(len(t) == 3 for t in triangles)
    assert len(faces)-len(dual_edges)+len(triangles)+1 == 2
    assert all(len(adj[v]) in (5, 6) for v in adj if v not in boundary)
    assert [len(adj[v]) for v in boundary] == [5, 4, 4, 5, 3, 5]

    text = (LEAN/'L0FacialHistoryObstruction.lean').read_text()
    def field(name):
        row = re.search(r'^def '+name+r'\b[^\n]*:= !\[([0-9, ]+)\]', text, re.MULTILINE)
        assert row is not None
        return tuple(1+int(c) for c in row.group(1).split(','))
    def potential(state):
        value = {0: 0}; queue = deque([0])
        while queue:
            u = queue.popleft()
            for v in sorted(adj[u]):
                expected = value[u] ^ state[edge_index[native.edge(u, v)]]
                if v in value: assert value[v] == expected
                else: value[v] = expected; queue.append(v)
        assert len(value) == len(faces)
        assert all(value[u] != value[v] for u in adj for v in adj[u])
        assert all(len({value[v] for v in t}) == 3 for t in triangles)
        assert all(state[len(edges)+p] == value[boundary[p]] ^ value[boundary[(p+1)%6]] for p in range(6))
        return value
    first = field('initialAssignment'); last = field('afterSecondAssignment')
    first_value = potential(first); last_value = potential(last)
    b = [first_value[v] for v in boundary]
    assert b[0] == b[4] and b[1] == b[3] and b[2] == b[5]
    assert native.rim(first[-6:]) is None
    allowed_u = set(range(4))-{b[i] for i in (0, 1, 4, 5)}
    allowed_v = set(range(4))-{b[i] for i in (1, 2, 3, 4)}
    assert allowed_u == allowed_v == {1}

    # A literal induced subgraph suffices: its first vertex in any deletion
    # order would retain at least four neighbours. No search is needed.
    core = set(adj)-{boundary[4]}
    assert len(core) == 21
    core_degrees = [len(adj[v]&core) for v in sorted(core)]
    assert min(core_degrees) == 4

    # This is a maximal face-vertex component, distinct from a physical
    # edge-colour component. It records failure of a path-only description.
    pair = {0, 2}; component = {0}; queue = [0]
    for u in queue:
        for v in sorted(adj[u]):
            if first_value[v] in pair and v not in component:
                component.add(v); queue.append(v)
    assert first_value[0] in pair
    branches = sorted(adj[0]&component)
    assert branches == [1, 3, 11]
    assert all(first_value[v] == 2 for v in branches)

    new_faces = native.facewalk(new)
    new_dart_face = {d: i for i, face in enumerate(new_faces) for d in face}
    face_map = {}
    for u in retained:
        for slot, v in enumerate(old[u]):
            target = new[u][slot]
            for before, after in [((u, v), (u, target)), ((v, u), (target, u))]:
                i, j = dart_face[before], new_dart_face[after]
                if i in face_map: assert face_map[i] == j
                else: face_map[i] = j
    assert len(face_map) == len(faces) and len(set(face_map.values())) == len(faces)
    new_core = set(new)-set(retained)
    inner = [i for i, f in enumerate(new_faces) if {u for u, _ in f} <= new_core]
    assert len(inner) == 2 and all(len(new_faces[i]) == 5 for i in inner)
    mapped_boundary = [face_map[v] for v in boundary]
    neighbour_sets = {i: {new_dart_face[v, u] for u, v in new_faces[i]} for i in inner}
    inner_u = next(i for i in inner if {mapped_boundary[j] for j in (0, 1, 4, 5)} <= neighbour_sets[i])
    inner_v = next(i for i in inner if i != inner_u)
    assert neighbour_sets[inner_v] == {inner_u} | {mapped_boundary[j] for j in (1, 2, 3, 4)}
    assert neighbour_sets[inner_u] == {inner_v} | {mapped_boundary[j] for j in (0, 1, 4, 5)}

    rim = native.rim(last[-6:]); assert rim is not None
    terminal_b = [last_value[v] for v in boundary]
    terminal_is_path = all(len({terminal_b[i] for i in t}) == 3
                           for t in [(0, 1, 5), (5, 1, 4), (4, 1, 2), (4, 2, 3)])
    assert not terminal_is_path
    u = rim[7] ^ terminal_b[0]; v = u ^ rim[8]
    expected = [u ^ terminal_b[1], v ^ terminal_b[1], v ^ terminal_b[2],
                v ^ terminal_b[3], v ^ terminal_b[4], u ^ terminal_b[4],
                u ^ terminal_b[5], u ^ terminal_b[0], u ^ v]
    assert expected == rim
    new_value = {face_map[i]: c for i, c in last_value.items()}
    new_value.update({inner_u: u, inner_v: v})
    assert all(new_value[i] != new_value[new_dart_face[y, x]]
               for i, f in enumerate(new_faces) for x, y in f)
    paths = [Path(__file__).resolve(), source, LEAN/'L0FacialHistoryObstruction.lean',
             LEAN/'L0BoundarySectorSemantics.lean', LEAN/'L0BoundarySectorSemanticsAudit.lean']
    return {'native_endpoints_vertices': old_receipt['endpoint_vertices'],
            'ordered_sector_faces': boundary, 'ordered_sector_colours': b,
            'boundary_degrees': [len(adj[i]) for i in boundary],
            'disc_vertices_edges_triangles': [len(faces), len(dual_edges), len(triangles)],
            'initial_allowed_inner_colours': [sorted(allowed_u), sorted(allowed_v)],
            'initial_path_and_failed_rim_checked': True,
            'literal_terminal_rim_face_interpretation_checked': True,
            'terminal_remains_in_smaller_path_relation': terminal_is_path,
            'four_core_vertices': sorted(core), 'four_core_minimum_degree': min(core_degrees),
            'branched_face_component': sorted(component), 'branch_vertex_neighbours': [0, branches],
            'direct_Florek_H6_marked_boundary_hypothesis_failed': True,
            'Florek_H6_outer_boundary_degree': 4,
            'colourings_enumerated': 0, 'global_L0_refuted': False,
            'sha256': {str(p.relative_to(REPO)): hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    result = replay()
    if args.check:
        saved = json.loads((HERE/'l0-sector-source-measurements.json').read_text())
        assert saved['program_result'] == result
        print('Sector replay passed: exact dual disc, path and rim faces, native guards, induced four-core and branched current face component. No colouring enumeration.')
    else:
        print(json.dumps(result, indent=2))


if __name__ == '__main__': main()
