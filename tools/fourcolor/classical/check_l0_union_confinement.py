"""Replay a native counterexample to confinement in the union of two shores.

The graph and field are reused from the source-parity-return fixture.
Only one actual component, its facial shore, and a five-edge active escape
path are retained. No graph, colouring or history search is performed.
Native geometry is independently program checked; the actual switches,
shared complete readings and component escape are kernel checked in
L0UnionConfinementObstruction. This is not an unrestricted L0 obstruction.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re

from check_l0_source_parity_return import replay as replay_source
from check_l0_facial_history_obstruction import components, facewalk
from check_branched_constructor_repair import edge, old_path_field

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
INPUT = HERE/'l0-union-confinement-input.json'
RECEIPT = HERE/'l0-union-confinement-replay.json'
PROOF = ROOT/'lean/mettapedia/Mettapedia/GraphTheory/FourColor/L0UnionConfinementObstruction.lean'


def replay():
    source_receipt = replay_source()
    given = json.loads(INPUT.read_text())
    source = HERE/given['source_fixture']
    raw = json.loads(source.read_text())
    rotation = {int(v): ws for v, ws in raw['smaller_rotation'].items()}
    path = raw['path']
    ports = raw['ports']
    physical = list(map(tuple, raw['exterior_edges']))
    source_edges = physical+[edge(path[i], path[i+1]) for i in range(3)]
    assert len(source_edges) == len(set(source_edges)) == 87
    incidence = list(map(set, source_edges))
    kept = set(rotation)-set(path)
    exterior_incidence = [set(e) & kept for e in physical]

    def proper(field, inc):
        return all({field[e] for e, vs in enumerate(inc) if v in vs} == {1, 2, 3}
                   for v in set().union(*inc))

    original = tuple(raw['initial_field'])
    first = raw['return_history'][0]
    assert given['exterior_stage'] == 1 and first['pair'] == [1, 2]
    assert set(first['chain']) in [set(c) for c in components(original, exterior_incidence, (1, 2))]
    current = tuple(3-c if i in first['chain'] else c for i, c in enumerate(original))
    assert proper(current, exterior_incidence)

    def mates(field, pair):
        result = list(range(6))
        for component in components(field, exterior_incidence, pair):
            active_ports = [e-78 for e in component if 78 <= e < 84]
            assert len(active_ports) in (0, 2)
            if active_ports:
                a, b = active_ports
                result[a], result[b] = b, a
        return result

    pairs = ((1, 2), (1, 3), (2, 3))
    packets = [[mates(field, pair) for pair in pairs] for field in (original, current)]
    assert packets == [
        [[5, 1, 2, 4, 3, 0], [0, 5, 4, 3, 2, 1], [1, 0, 3, 2, 4, 5]],
        [[5, 1, 2, 4, 3, 0], [4, 2, 1, 3, 0, 5], [0, 5, 3, 2, 4, 1]]]
    internal = old_path_field(path, ports, current[-6:])
    assert internal is not None
    assignment = dict(zip(physical, current)) | internal
    full = tuple(assignment[e] for e in source_edges)
    assert proper(full, incidence)
    marked = next(c for c in components(full, incidence, (1, 2)) if 78 in c)
    selected = given['exchange_component']
    pair = tuple(c+1 for c in given['exchange_pair'])
    assert pair == (2, 3) and all(e < 78 for e in selected)
    assert set(selected) in [set(c) for c in components(current, exterior_incidence, pair)]
    assert set(selected) in [set(c) for c in components(full, incidence, pair)]
    assert all(incidence[e] & incidence[f] for e, f in zip(selected, selected[1:]))
    changed = tuple(sum(pair)-c if i in selected else c for i, c in enumerate(full))
    exterior_changed = tuple(sum(pair)-c if i in selected else c for i, c in enumerate(current))
    assert proper(changed, incidence) and proper(exterior_changed, exterior_incidence)
    assert changed[:84] == exterior_changed and current[-6:] == exterior_changed[-6:]

    # Canonical representatives prevent face-index drift between decoders.
    def canonical(face):
        i = face.index(min(face))
        return face[i:]+face[:i]
    faces = sorted((canonical(f) for f in facewalk(rotation)), key=lambda f: f[0])
    assert len(faces) == 31
    incident = {e: {i for i, f in enumerate(faces) if e in {edge(*d) for d in f}}
                for e in source_edges}
    assert all(len(fs) == 2 for fs in incident.values())
    right, = incident[edge(*ports[2])] & incident[edge(*ports[3])]

    def shore(cycle):
        excluded = {source_edges[e] for e in cycle}
        adjacent = [set() for _ in faces]
        for e, (a, b) in ((e, sorted(fs)) for e, fs in incident.items()):
            if e not in excluded:
                adjacent[a].add(b)
                adjacent[b].add(a)
        reached, queue = {right}, [right]
        for f in queue:
            for g in adjacent[f]-reached:
                reached.add(g)
                queue.append(g)
        result = set(range(len(faces)))-reached
        assert {source_edges[e] for e in cycle} == {
            e for e, fs in incident.items() if len(fs & result) == 1}
        return result

    A, F = shore(marked), shore(selected)
    assert sorted(A) == given['A_faces'] and sorted(F) == given['F_faces']
    assert [list(faces[i][0]) for i in sorted(A)] == given['A_face_roots']
    assert [list(faces[i][0]) for i in sorted(F)] == given['F_face_roots']
    union = A | F
    support = {i for i, e in enumerate(source_edges) if incident[e] & union}
    assert sorted(support) == given['union_edges']
    assert set(marked) | set(selected) <= support
    assert all(changed[e] == full[e] for e in range(87) if e not in support)
    new_marked = next(c for c in components(changed, incidence, (1, 2)) if 78 in c)
    new_shore = shore(new_marked)
    route = given['escape_path']
    escaped = given['escape_edge']
    assert len(route) == 5 and route[0] == 78 and route[-1] == escaped
    assert all(changed[e] in (1, 2) for e in route)
    assert all(e != f and incidence[e] & incidence[f] for e, f in zip(route, route[1:]))
    assert escaped in new_marked and escaped not in support
    assert (len(A), len(F), len(union), len(new_shore)) == (8, 9, 15, 20)

    # The bad selected exchange does not refute existence of a useful
    # alternative. Undo the marked switch, then use the original closed
    # blue/purple circuit through edge zero, already present in the source
    # component certificate. Both complete current components stay in the
    # SAME fixed union. This reaches a smaller marked shore.
    assert set(first['chain']) in [set(c) for c in components(current, exterior_incidence, (1, 2))]
    assert set(first['chain']) <= support
    alternative = next(c for c in components(original, exterior_incidence, (2, 3)) if 0 in c)
    assert set(alternative) <= support and all(e < 78 for e in alternative)
    alt_assignment = dict(zip(physical, original)) | old_path_field(path, ports, original[-6:])
    alt_source = tuple(alt_assignment[e] for e in source_edges)
    alt_after = tuple(5-c if e in alternative else c for e, c in enumerate(alt_source))
    assert proper(alt_after, incidence)
    alt_marked = next(c for c in components(alt_after, incidence, (1, 2)) if 78 in c)
    alternative_area = len(shore(alt_marked))
    assert alternative_area == 2 < len(A)

    proof = PROOF.read_text()
    for name, values in (('exchangeTrace', selected), ('unionEdges', sorted(support)), ('escapeTrace', route)):
        literal = re.search(r'\bdef '+name+r'[^\n]*:=\s*([\[{][^\]}]*[\]}])', proof)[1]
        assert list(map(int, re.findall(r'\d+', literal))) == values
    return {
        'input_sha256': hashlib.sha256(INPUT.read_bytes()).hexdigest(),
        'source_sha256': hashlib.sha256(source.read_bytes()).hexdigest(),
        'proof_sha256': hashlib.sha256(PROOF.read_bytes()).hexdigest(),
        'source_replay_scope': source_receipt.get('kind', source_receipt.get('scope', 'Existing native source replay passed.')),
        'source_vertices': 58, 'larger_vertices': 62,
        'original_marked_faces': 8, 'exchange_faces': 9, 'union_faces': 15, 'new_marked_faces': 20,
        'original_marked_edges': len(marked), 'exchange_component_edges': len(selected),
        'union_edges': len(support), 'new_marked_component_edges': len(new_marked),
        'escape_path': route, 'escaped_edge': list(source_edges[escaped]),
        'ports_unchanged': True, 'switch_unchanged_outside_union': True,
        'canonical_C_and_marked_D_packets_program_checked': packets,
        'new_marked_component_confined_to_union': False,
        'alternative_same_union_history': {
            'steps': 2, 'component_sizes': [len(first['chain']), len(alternative)],
            'new_marked_faces': alternative_area,
            'scope': 'Program replay of one useful alternative, not a uniform selector.'},
        'geometry_scope': 'Independent program check of native rotations and literal facial shores.',
        'kernel_scope': 'Actual source and exterior switches, complete field readback, five-edge path and component escape.',
        'new_graph_inputs': 0, 'new_literal_colour_fields': 0, 'new_colouring_orbit_table_bytes': 0,
        'whole_class_minimum_exhibited': False, 'unrestricted_L0_refuted': False,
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
    print(json.dumps({k: result[k] for k in ('original_marked_faces', 'exchange_faces', 'union_faces',
          'new_marked_faces', 'escape_path', 'new_graph_inputs', 'new_literal_colour_fields', 'unrestricted_L0_refuted')}))


if __name__ == '__main__':
    main()
