"""Replay a canonical return that loses an intermediate marked-region gain.

One preserved native incidence and one already preserved field are read.
Actual components are recomputed after each switch. The specified return
restores the complete original field; a different continuation from the
same intermediate field reconstructs the literal larger rim. No colouring
or history search is performed. Native geometry and the face counts are
program checks; component identities and rim witnesses are Lean checked.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re

from check_branched_constructor_repair import edge, expanded_layout, insert, ordered_ports
from check_l0_facial_history_obstruction import components, facewalk
from check_l0_path_preservation import native

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PROOF = ROOT/'lean/mettapedia/Mettapedia/GraphTheory/FourColor/L0BoundaryRoundTripObstruction.lean'
SOURCE_PROOF = PROOF.with_name('L0SourceParityReturnObstruction.lean')
INPUT = HERE/'l0-boundary-round-trip-input.json'
RECEIPT = HERE/'l0-boundary-round-trip-replay.json'


def replay():
    given = json.loads(INPUT.read_text())
    source_path = HERE/given['source_fixture']
    assert hashlib.sha256(source_path.read_bytes()).hexdigest() == given['source_sha256']
    source = json.loads(source_path.read_text())
    rotation = {int(v): list(ws) for v, ws in source['smaller_rotation'].items()}
    path = tuple(source['path']); ports = ordered_ports(rotation, path)
    assert ports == list(map(tuple, source['ports']))
    target, vertices = insert(rotation, path, ports, expanded_layout(path, ports))
    assert target == {int(v): list(ws) for v, ws in source['larger_rotation'].items()}
    native_geometry = [native(rotation), native(target)]
    kept = set(rotation)-set(path)
    edges = sorted({edge(v, w) for v in kept for w in rotation[v] if w in kept})
    physical = edges+[edge(*p) for p in ports]
    assert physical == list(map(tuple, source['exterior_edges']))
    incidence = [set(e) & kept for e in physical]
    base = len(edges)
    assert base == 78 and len(physical) == 84
    encoded = re.search(r'^def inc[^\n]+', SOURCE_PROOF.read_text(), re.MULTILINE).group()
    assert [set(map(int, s.split(','))) for s in re.findall(r'\{([0-9, ]+)\}', encoded)] == incidence
    assert [{e-base for e in chain if e >= base} for chain in given['chains']] == [
        {2, 3}, {0, 1}, {3, 4}]

    def proper(field, inc):
        return all({field[e] for e, vs in enumerate(inc) if v in vs} == {1, 2, 3}
                   for v in set().union(*inc))

    def switch(field, pair, chain):
        assert set(chain) in list(map(set, components(field, incidence, pair)))
        assert all(incidence[e] & incidence[f] for e, f in zip(chain, chain[1:]))
        following = tuple(sum(pair)-c if i in chain else c for i, c in enumerate(field))
        assert proper(following, incidence)
        return following

    initial = tuple(given['initial_field'])
    assert proper(initial, incidence) and initial[-6:] == (2, 3, 3, 2, 1, 1)
    first = switch(initial, (2, 3), given['chains'][0])
    assert first[-6:] == (2, 3, 2, 3, 1, 1)
    middle = switch(first, (2, 3), given['chains'][1])
    assert middle[-6:] == (3, 2, 2, 3, 1, 1)
    normalized = tuple(5-c if c in (2, 3) else c for c in middle)
    assert normalized == initial
    current = middle
    global_components = components(middle, incidence, (2, 3))
    for chain in global_components:
        current = switch(current, (2, 3), chain)
    assert current == normalized
    assert all(set(chain) & set(range(base, base+6))
               for chain in components(initial, incidence, (2, 3)))
    finished = switch(first, (1, 3), given['chains'][2])
    rim = given['rim']
    rim_edges = [edge(vertices[i], vertices[(i+1) % 8]) for i in range(8)]+[edge(vertices[1], vertices[5])]
    target_field = dict(zip(edges, finished[:base]))
    target_field.update({edge(vertices[p], outside): finished[base+i]
                         for i, (p, (_, outside)) in enumerate(zip(expanded_layout(path, ports)[1], ports))})
    target_field.update(dict(zip(rim_edges, rim)))
    target_edges = sorted({edge(v, w) for v, ws in target.items() for w in ws})
    assert set(target_field) == set(target_edges)
    assert proper(tuple(target_field[e] for e in target_edges), list(map(set, target_edges)))

    faces = facewalk(rotation)
    face_of = {d: i for i, face in enumerate(faces) for d in face}
    at_root = {face_of[ports[0]], face_of[ports[0][::-1]]}
    at_other_port = {face_of[ports[5]], face_of[ports[5][::-1]]}
    assert len(at_root & at_other_port) == 1
    inside_root = next(iter(at_root & at_other_port))
    outside_root = next(iter(at_root-{inside_root}))
    assert inside_root != outside_root and len(faces[inside_root]) == 5
    all_edges = sorted({edge(v, w) for v, ws in rotation.items() for w in ws})
    source_inc = list(map(set, all_edges))
    edge_faces = {e: {face_of[e], face_of[e[::-1]]} for e in all_edges}

    def shore(field):
        interior = {edge(path[i], path[i+1]): c
                    for i, c in enumerate(given['old_path_colours'])}
        full = dict(zip(physical, field)) | interior
        assert set(full) == set(all_edges)
        full_values = tuple(full[e] for e in all_edges)
        assert proper(full_values, source_inc)
        root = all_edges.index(physical[base])
        boundary = next(set(c) for c in components(full_values, source_inc, (1, 2)) if root in c)
        dual = [set() for _ in faces]
        for i, e in enumerate(all_edges):
            if i not in boundary:
                a, b = edge_faces[e]; dual[a].add(b); dual[b].add(a)
        result = {inside_root}; queue = [inside_root]
        for f in queue:
            for g in dual[f]-result:
                result.add(g); queue.append(g)
        assert outside_root not in result
        assert {i for i, e in enumerate(all_edges) if len(edge_faces[e] & result) == 1} == boundary
        return sorted(result)

    shores = list(map(shore, (initial, first, normalized)))
    areas = list(map(len, shores)); assert areas == given['expected_areas'] == [13, 2, 13]
    assert areas[1] < areas[0] and areas[2] == areas[0]
    proof = PROOF.read_text()
    for i, field in enumerate((initial, first, middle, finished)):
        match = re.search(r'^def value'+str(i)+r'[^\n]+!\[([0-9, ]+)\]', proof, re.MULTILINE)
        assert tuple(int(c)+1 for c in match[1].split(',')) == field
    match = re.search(r'^def chains[^\n]+!\[([\s\S]*?)\]\ndef pairs', proof, re.MULTILINE)
    assert [list(map(int, s.split(','))) for s in re.findall(r'\[([0-9, ]+)\]', match[1])] == given['chains']
    palette = {'red': 1, 'blue': 2, 'purple': 3}
    match = re.search(r'^def rim[^\n]+!\[([^\]]+)\]', proof, re.MULTILINE)
    assert [palette[c.strip()] for c in match[1].split(',')] == rim
    return {
        'input_sha256': hashlib.sha256(INPUT.read_bytes()).hexdigest(),
        'proof_sha256': hashlib.sha256(PROOF.read_bytes()).hexdigest(),
        'source_incidence_proof_sha256': hashlib.sha256(SOURCE_PROOF.read_bytes()).hexdigest(),
        'source_sha256': given['source_sha256'],
        'native_geometry': native_geometry,
        'ordered_ports': [list(p) for p in ports],
        'fixed_original_root_darts': [
            list(next(d for d in faces[f] if edge(*d) == edge(*ports[0])))
            for f in (inside_root, outside_root)],
        'marked_areas_original_intermediate_returned': areas,
        'original_marked_faces': shores[0], 'intermediate_marked_faces': shores[1],
        'returned_marked_faces': shores[2],
        'same_complete_returned_field': True,
        'all_blue_purple_components_meet_ports': True,
        'physical_component_sizes': list(map(len, given['chains'])),
        'global_permutation_physical_components': len(global_components),
        'alternative_two_component_rim_reconstruction': True,
        'rejected_assertion': 'The specified canonical return preserves a strict intermediate decrease of the marked shore.',
        'geometry_scope': 'Independent program check of native rotations, ordered sewing, fixed original root faces and exact facial shores.',
        'kernel_scope': 'Literal proper fields, three actual current component switches, no closed blue/purple component, identical returned complete field, and the alternative literal rim witness.',
        'new_graph_inputs': 0, 'new_colouring_orbit_tables': 0,
        'stored_initial_colour_fields': 1, 'stored_derived_colour_fields': 3,
        'stored_actual_component_traces': 3,
        'permanently_blocked_class_exhibited': False, 'universal_L0_refuted': False,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    result = replay()
    if args.check:
        assert result == json.loads(RECEIPT.read_text()), 'Saved replay receipt differs.'
    else:
        RECEIPT.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({k: result[k] for k in (
        'marked_areas_original_intermediate_returned', 'same_complete_returned_field',
        'physical_component_sizes', 'alternative_two_component_rim_reconstruction', 'universal_L0_refuted')}))


if __name__ == '__main__':
    main()
