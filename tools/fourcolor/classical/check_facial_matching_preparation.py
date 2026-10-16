"""Replay the odd-region obstruction in an existing native source.

The input is the already retained source-parity-return fixture. No new
colourings are enumerated. A linear graph traversal extracts an odd cycle
in the facial support, then the literal rotation checks its facial shores.
This is program evidence for the geometry, not a Lean fixture certificate.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re

from check_branched_constructor_repair import edge, old_path_field
from check_l0_facial_history_obstruction import components, facewalk
from check_l0_source_parity_return import replay as source_replay
from check_l0_two_phase_selection import ready

HERE = Path(__file__).resolve().parent
INPUT = HERE/'l0-source-parity-return-input.json'
RECEIPT = HERE/'facial-matching-preparation-replay.json'
HISTORY = HERE/'facial-matching-compensation-history.json'


def odd_cycle(vertices, edges):
    adjacent = {v: [] for v in vertices}
    for a, b in sorted(edges):
        adjacent[a].append(b)
        adjacent[b].append(a)
    parity, parent = {}, {}
    for root in vertices:
        if root in parity:
            continue
        parity[root], parent[root] = False, None
        queue = [root]
        for a in queue:
            for b in adjacent[a]:
                if b not in parity:
                    parity[b], parent[b] = not parity[a], a
                    queue.append(b)
                elif parity[a] == parity[b]:
                    left, right = [], []
                    x, y = a, b
                    while x is not None:
                        left.append(x)
                        x = parent[x]
                    while y is not None:
                        right.append(y)
                        y = parent[y]
                    lca = next(v for v in left if v in right)
                    return left[:left.index(lca)+1] + right[:right.index(lca)][::-1]
    raise AssertionError('The prescribed support has no odd cycle')


def replay():
    source_replay()
    data = json.loads(INPUT.read_text())
    rotation = {int(v): ns for v, ns in data['smaller_rotation'].items()}
    ports = list(map(tuple, data['ports']))
    path = data['path']
    exterior = list(map(tuple, data['exterior_edges']))
    field = tuple(data['initial_field'])
    inner = old_path_field(path, ports, field[-6:])
    assert inner is not None
    sewn = dict(zip(exterior, field)) | inner
    edges = exterior + [edge(path[i], path[i+1]) for i in range(3)]
    colours = tuple(sewn[e] for e in edges)
    assert all({sewn[edge(v, w)] for w in ns} == {1, 2, 3}
               for v, ns in rotation.items())

    faces = facewalk(rotation)
    face = faces[1]
    assert [v for v, _ in face] == [0, 7, 6, 21, 45, 44]
    face_edges = [edges.index(edge(*d)) for d in face]
    assert [colours[e] for e in face_edges] == [3, 2, 3, 2, 1, 2]
    pair = (1, 3)
    actual = components(colours, list(map(set, edges)), pair)
    seen = {frozenset(c) for c in actual}
    assert seen == {frozenset(c) for c in data['endpoint_source_components'][0][1]}
    meeting = [K for K in actual if set(face_edges) & set(K)]
    assert len(meeting) == 1
    assert {colours[e] for e in set(face_edges) & set(meeting[0])} == set(pair)

    matching = {e for e in edges if sewn[e] == 2} ^ {edges[e] for e in face_edges}
    assert all(sum(edge(v, w) in matching for w in ns) == 1 for v, ns in rotation.items())
    residual = {v: sorted(w for w in ns if edge(v, w) not in matching)
                for v, ns in rotation.items()}
    assert all(len(ns) == 2 for ns in residual.values())
    used, circuits = set(), []
    for root in sorted(rotation):
        if root in used:
            continue
        circuit, previous, current = [root], root, min(residual[root])
        while current != root:
            circuit.append(current)
            previous, current = current, next(w for w in residual[current] if w != previous)
        assert len(set(circuit)) == len(circuit)
        circuits.append(circuit)
        used.update(circuit)
    assert [len(c) for c in circuits] == [25, 9, 24]
    nine = circuits[1]
    nine_edges = [edges.index(edge(a, b)) for a, b in zip(nine, nine[1:] + nine[:1])]
    assert nine_edges == [4, 36, 37, 39, 40, 48, 47, 49, 5]
    proof = HERE.parents[2]/'lean/mettapedia/Mettapedia/GraphTheory/FourColor/FacialMatchingOddCycleObstruction.lean'
    text = proof.read_text()
    face_literal = re.search(r'^def faceEdges[^\n]*\{([0-9, ]+)\}', text, re.MULTILINE).group(1)
    cycle_literal = re.search(r'^def oddEdges[^\n]*!\[([0-9, ]+)\]', text, re.MULTILINE).group(1)
    assert list(map(int, face_literal.split(','))) == face_edges
    assert list(map(int, cycle_literal.split(','))) == nine_edges

    twenty_five = circuits[0]
    twenty_five_edges = [edges.index(edge(a, b))
                         for a, b in zip(twenty_five, twenty_five[1:] + twenty_five[:1])]
    kept = set(rotation) - set(path)
    assert all(set(edges[e]) <= kept for e in nine_edges + twenty_five_edges)
    assert set(nine_edges).isdisjoint(twenty_five_edges)
    assert all(e < len(exterior) - 6 for e in nine_edges + twenty_five_edges)
    exterior_proof = proof.with_name('FacialMatchingExteriorObstruction.lean').read_text()
    exterior_face = re.search(r'^def faceEdges[^\n]*\{([0-9, ]+)\}',
                              exterior_proof, re.MULTILINE).group(1)
    assert list(map(int, exterior_face.split(','))) == face_edges
    for name, identifiers in (('nineEdges', nine_edges), ('twentyFiveEdges', twenty_five_edges)):
        literal = re.search(r'^def ' + name + r'[^=]*:=\s*!\[([0-9, ]+)\]',
                            exterior_proof, re.MULTILINE).group(1)
        assert list(map(int, literal.split(','))) == identifiers

    commands = json.loads(HISTORY.read_text())
    assert commands['source_input'] == INPUT.name
    assert commands['passive_colour'] == 2
    assert commands['face_edge_identifiers'] == face_edges
    exterior_incidence = [set(e) & kept for e in exterior]
    stars = {v: {e for e, vs in enumerate(exterior_incidence) if v in vs} for v in kept}
    current = field
    for command in commands['steps']:
        chosen, colours_pair = set(command['component']), tuple(command['pair'])
        assert len(chosen) == len(command['component'])
        assert chosen in list(map(set, components(current, exterior_incidence, colours_pair)))
        current = tuple(sum(colours_pair)-c if e in chosen else c
                        for e, c in enumerate(current))
        assert all({current[e] for e in star} == {1, 2, 3} for star in stars.values())
    assert all((current[e] == 2) == (field[e] != 2) for e in face_edges)
    additions = [[e for e in circuit if current[e] == 2 and field[e] != 2]
                 for circuit in (nine_edges, twenty_five_edges)]
    assert all(additions) and all(e not in face_edges for es in additions for e in es)
    assert old_path_field(path, ports, current[-6:]) is None
    assert not ready(current[-6:])

    support = {edges[e] for e in set(face_edges) | set().union(*map(set, meeting))}
    cycle = odd_cycle(sorted(rotation), support)
    assert len(cycle) % 2 == 1 and len(set(cycle)) == len(cycle)
    cycle_edges = {edge(a, b) for a, b in zip(cycle, cycle[1:] + cycle[:1])}
    assert cycle_edges <= support
    incident = {e: set() for e in edges}
    for f, darts in enumerate(faces):
        for dart in darts:
            incident[edge(*dart)].add(f)
    assert all(len(fs) == 2 for fs in incident.values())
    dual = [set() for _ in faces]
    for e, (a, b) in ((e, sorted(fs)) for e, fs in incident.items()):
        if e not in cycle_edges:
            dual[a].add(b)
            dual[b].add(a)
    side = {0}
    queue = [0]
    for f in queue:
        for g in sorted(dual[f] - side):
            side.add(g)
            queue.append(g)
    other = set(range(len(faces))) - side
    assert side and other
    reached = {min(other)}
    queue = list(reached)
    for f in queue:
        for g in sorted(dual[f] - reached):
            reached.add(g)
            queue.append(g)
    assert reached == other
    assert {e for e, fs in incident.items() if len(fs & side) == 1} == cycle_edges
    pentagons = [sorted(f for f in shore if len(faces[f]) == 5) for shore in (side, other)]
    assert all(len(fs) % 2 == 1 for fs in pentagons)
    return {
        'kind': 'One native source facial-support obstruction, without colouring search',
        'input': INPUT.name,
        'input_sha256': hashlib.sha256(INPUT.read_bytes()).hexdigest(),
        'source_vertices': len(rotation),
        'face_vertices': [v for v, _ in face],
        'face_colours': [colours[e] for e in face_edges],
        'passive_colour': 2,
        'preparation_pair': list(pair),
        'nonpassive_face_edges_share_one_actual_source_component': True,
        'full_source_same_pair_preparation_impossible_at_any_history_length': True,
        'flipped_passive_matching_one_per_source_vertex': True,
        'flipped_matching_residual_circuit_lengths': [len(c) for c in circuits],
        'odd_nine_cycle_vertices': nine,
        'odd_nine_cycle_source_edge_identifiers': nine_edges,
        'no_source_field_theorem': 'FacialMatchingOddCycleObstruction.no_source_field',
        'both_odd_circuits_wholly_in_retained_exterior': True,
        'odd_twenty_five_cycle_source_edge_identifiers': twenty_five_edges,
        'no_exterior_field_theorem': 'FacialMatchingExteriorObstruction.no_exterior_field',
        'compensation_theorem': 'FacialMatchingExteriorObstruction.two_exterior_compensations',
        'compensating_history': HISTORY.name,
        'compensating_history_sha256': hashlib.sha256(HISTORY.read_bytes()).hexdigest(),
        'actual_compensating_switches': len(commands['steps']),
        'passive_additions_on_disjoint_circuits': additions,
        'compensating_endpoint_in_path_domain': False,
        'compensating_endpoint_in_Ready': False,
        'compensating_history_kernel_certified': False,
        'odd_cycle_vertices': cycle,
        'odd_cycle_length': len(cycle),
        'exact_connected_facial_shore_sizes': [len(side), len(other)],
        'shore_pentagons': pentagons,
        'geometry_kernel_certified': False,
        'source_component_partition_already_kernel_checked': True,
        'new_native_graph_inputs': 0,
        'L0_refuted': False,
        'scope': 'A hexagonal face alone does not supply source preparation. '
                 'Its relevant support contains an actual odd cycle with odd pentagon '
                 'counts on both connected facial shores. Flipping its passive matching '
                 'gives odd residual circuits, so no proper source field realizes that '
                 'matching, even on the exterior alone. A proper exterior field performing '
                 'the face change must add passive edges on both disjoint exterior odd '
                 'circuits. A three-switch physical control performs that change with '
                 'compensations; its endpoint still misses both S and Ready. This does '
                 'not obstruct all exterior histories or prove a progressing selector.',
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    result = replay()
    if args.check:
        assert json.loads(RECEIPT.read_text()) == result, 'Stale replay receipt'
    else:
        RECEIPT.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
