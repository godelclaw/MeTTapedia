#!/usr/bin/env python3
"""Check new P2 hypotheses against two preserved physical obstructions.

Two preserved sources satisfy the geometric internal-six test. Literal
configuration occurrences nevertheless exclude them under retained62.
A separate hexagon-free source shows that those structural restrictions
do not bound the junction of an actual Kempe exchange by six edges.
The configuration graphs are decoded from the pinned Emery/Gonthier programs
using the existing finite-array mirror. Its equivalence to the Lean decoder
is not a theorem here. No P2 law or Kempe selection theorem is inferred.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re

import networkx as nx

import configuration_map_isomorphism as decoder
from check_branched_constructor_repair import class_check
from check_p2_internal_six import admission_checks, dual_rotation
from check_l0_facial_history_obstruction import components

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PROGRAMS = ROOT / 'lean/externals/fourcolor/FourColor/Configurations.lean'
INDICES = ROOT / 'lean/fourcolor-classical/MettapediaFourColor/P2Replay62Base.lean'
RECEIPT = HERE / 'p2-structural-inputs-measurements.json'
INPUTS = ('l0-source-parity-return-input.json', 'l0-neutral-minimum-input.json')
COUNTERMODEL = HERE / 'p2-hexagon-free-junction-input.json'


def face_walks(rotation):
    seen, result = set(), []
    for u, neighbors in rotation.items():
        for v in neighbors:
            if (u, v) in seen:
                continue
            walk, current = [], (u, v)
            while current not in seen:
                seen.add(current)
                a, b = current
                walk.append(a)
                current = b, rotation[b][(rotation[b].index(a) + 1) % len(rotation[b])]
            assert current == (u, v)
            result.append(walk)
    return result


def patterns():
    assert hashlib.sha256(PROGRAMS.read_bytes()).hexdigest() == \
        decoder.EXPECTED_HASHES['lean_programs']
    code = INDICES.read_text()
    selected = [int(x) for x in re.search(
        r'def indices : List Nat :=\s*\[([^]]+)\]', code)[1].split(',')]
    assert len(selected) == len(set(selected)) == 62
    programs = decoder.inventory.read_lean_programs(PROGRAMS.read_text())
    result = {}
    for index in selected:
        decoded = decoder.decode(programs[index][2])
        vertices, orbits = decoder.classes(decoded['rotation'])
        rotation = {v: [vertices[decoded['edge'][d]] for d in darts]
                    for v, darts in enumerate(orbits)}
        boundary = decoded['boundary_faces']
        faces = face_walks(rotation)
        assert len(boundary) >= 6 and len(set(boundary)) == len(boundary)
        assert sorted(map(len, faces)) == [3] * (len(faces) - 1) + [len(boundary)]
        result[index] = dict(rotation=rotation, inner=set(rotation) - set(boundary),
                             triangles=[frozenset(f) for f in faces if len(f) == 3])
    return result


def occurrence(pattern, ambient):
    rotation, inner = pattern['rotation'], pattern['inner']
    degrees = Counter(map(len, ambient.values()))
    if any(degrees[d] < n for d, n in Counter(len(rotation[v]) for v in inner).items()):
        return None
    root = min(inner, key=lambda v: degrees[len(rotation[v])])
    triangles = {frozenset(f) for f in face_walks(ambient) if len(f) == 3}
    for image in ambient:
        if len(ambient[image]) != len(rotation[root]):
            continue
        for direction in (1, -1):
            for start in range(len(ambient[image])):
                mapping, used = {root: image}, {image}
                align, queue, valid = {root: start}, [root], True
                while queue and valid:
                    v = queue.pop()
                    w = mapping[v]
                    for k, neighbor in enumerate(rotation[v]):
                        target = ambient[w][(align[v] + direction * k) % len(ambient[w])]
                        if neighbor in mapping:
                            if mapping[neighbor] != target:
                                valid = False
                                break
                            continue
                        if target in used:
                            valid = False
                            break
                        mapping[neighbor] = target
                        used.add(target)
                        if neighbor in inner:
                            if len(ambient[target]) != len(rotation[neighbor]):
                                valid = False
                                break
                            align[neighbor] = (ambient[target].index(w) -
                                direction * rotation[neighbor].index(v)) % len(ambient[target])
                            queue.append(neighbor)
                if not valid or set(mapping) != set(rotation):
                    continue
                if not all(mapping[b] in ambient[mapping[a]]
                           for a, neighbors in rotation.items() for b in neighbors):
                    continue
                if not all(frozenset(mapping[v] for v in f) in triangles
                           for f in pattern['triangles']):
                    continue
                # Complete degrees and cyclic orders at the same interior vertices.
                assert len(set(mapping.values())) == len(mapping)
                assert all([mapping[n] for n in rotation[v]] == [
                    ambient[mapping[v]][(align[v] + direction * k) % len(ambient[mapping[v]])]
                    for k in range(len(rotation[v]))] for v in inner)
                return dict(vertices={str(v): mapping[v] for v in sorted(mapping)},
                            interior=sorted(inner), orientation=direction)
    return None


def hexagon_free_junction(retained):
    """Replay one structural countermodel, not a trapped L0 class."""
    raw = json.loads(COUNTERMODEL.read_text())
    graph = nx.Graph()
    graph.add_nodes_from(range(raw['triangulation_vertices']))
    graph.add_edges_from(raw['triangulation_edges'])
    assert len(graph) == 72 and Counter(dict(graph.degree()).values()) == {5: 52, 8: 20}
    admission = admission_checks(graph)
    assert admission['admitted']
    planar, embedding = nx.check_planarity(graph)
    assert planar
    dual_rotation_data = {v: list(embedding.neighbors_cw_order(v)) for v in graph}
    assert not any(occurrence(pattern, dual_rotation_data) for pattern in retained.values())
    rotation, primal_face = dual_rotation(graph)
    _, faces, labels = class_check(rotation)
    edges = sorted({tuple(sorted((v, w))) for v, neighbors in rotation.items() for w in neighbors})
    colors = raw['vertex_colours']
    assert len(colors) == len(graph) and all(0 <= c < 4 for c in colors)
    assert all(colors[v] != colors[w] for v, w in graph.edges())
    field = tuple(colors[primal_face[labels[v, w]]] ^ colors[primal_face[labels[w, v]]]
                  for v, w in edges)
    incidence = list(map(set, edges))
    assert all({field[i] for i, e in enumerate(edges) if v in e} == {1, 2, 3}
               for v in rotation)
    pair_k, pair_y = tuple(raw['marked_pair']), tuple(raw['exchange_pair'])
    assert pair_k == (1, 2) and pair_y in ((1, 3), (2, 3))
    k, = [set(c) for c in components(field, incidence, pair_k)
          if raw['marked_component_seed'] in c]
    y, = [set(c) for c in components(field, incidence, pair_y)
          if raw['exchange_component_seed'] in c]
    k_vertices = set().union(*(incidence[e] for e in k))
    y_vertices = set().union(*(incidence[e] for e in y))
    junction = k_vertices & y_vertices
    assert junction and y_vertices - k_vertices
    source = nx.Graph()
    source.add_nodes_from(rotation)
    source.add_edges_from(edges)
    induced = source.subgraph(junction)
    assert nx.is_connected(induced) and nx.cycle_basis(induced)
    assert all(induced.degree(v) >= 2 for v in junction)
    cut = [e for e in edges if (e[0] in junction) != (e[1] in junction)]
    assert len(cut) == raw['expected_junction_boundary'] == 12
    def facial_sides(component):
        dual = nx.Graph()
        dual.add_nodes_from(range(len(faces)))
        dual.add_edges_from((labels[v, w], labels[w, v])
                            for i, (v, w) in enumerate(edges) if i not in component)
        sides = sorted((set(s) for s in nx.connected_components(dual)),
                       key=lambda s: (len(s), sorted(s)))
        assert len(sides) == 2
        for side in sides:
            assert {i for i, (v, w) in enumerate(edges)
                    if (labels[v, w] in side) != (labels[w, v] in side)} == component
        return sides
    k_sides, y_sides = facial_sides(k), facial_sides(y)
    escaping_sides = [side for side in k_sides if all(not other <= side for other in y_sides)]
    assert escaping_sides
    marked_side = escaping_sides[0]
    switched = tuple(sum(pair_y) - c if i in y else c for i, c in enumerate(field))
    assert all({switched[i] for i, e in enumerate(edges) if v in e} == {1, 2, 3}
               for v in rotation)
    return dict(input=COUNTERMODEL.name,
        source_sha256=hashlib.sha256(COUNTERMODEL.read_bytes()).hexdigest(),
        cubic_vertices=len(rotation), internal_six=admission,
        facial_sizes=dict(Counter(map(len, face_walks(rotation)))),
        retained_occurrences=0, proper_full_field=True, actual_component_switch=True,
        essential_escape_off_marked_component=True, junction_vertices=len(junction),
        marked_facial_side=len(marked_side),
        every_exchange_facial_side_escapes_marked_side=True,
        connected_cyclic_junction=True, junction_boundary=len(cut), induced_leaves=0,
        failed_implication='Minimum face five, internal-six, retained62 absence and an actual essential cross-pair component imply junction boundary at most six.',
        least_obstruction_assumed=False, canonical_L0_packet_assumed=False,
        trapped_class_claimed=False, P2_refuted=False)


def replay():
    retained = patterns()
    common_degrees = set.intersection(*(
        {len(pattern['rotation'][v]) for v in pattern['inner']}
        for pattern in retained.values()))
    assert 6 in common_degrees
    cases = []
    for name in INPUTS:
        source = HERE / name
        raw = json.loads(source.read_text())
        rotation = {int(v): neighbors for v, neighbors in raw['larger_rotation'].items()}
        _, faces, labels = class_check(rotation)
        dual = {v: [labels[b, a] for a, b in face] for v, face in enumerate(faces)}
        graph = nx.Graph((v, w) for v, neighbors in dual.items() for w in neighbors)
        admitted = admission_checks(graph)
        assert admitted['admitted'] and min(map(len, dual.values())) >= 5
        occurrences = {i: occurrence(pattern, dual) for i, pattern in retained.items()}
        occurrences = {i: witness for i, witness in occurrences.items() if witness}
        assert 3 in occurrences
        cases.append(dict(input=name, source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),
            cubic_vertices=len(rotation), internal_six=admitted,
            retained_indices_present=list(occurrences),
            first_occurrence=occurrences[min(occurrences)], absence62=False))
    countermodel = hexagon_free_junction(retained)
    paths = [Path(__file__).resolve(), PROGRAMS, INDICES,
             Path(decoder.__file__), HERE.parent / 'classical_source_inventory.py',
             HERE / 'check_p2_internal_six.py', HERE / 'check_branched_constructor_repair.py',
             HERE / 'check_l0_facial_history_obstruction.py',
             HERE / 'check_stopped_residual_corridor.py', HERE / 'check_stopped_six_port_geometry.py']
    return dict(evidence='Independent finite program check, not a Lean occurrence theorem.',
        scope='Two old failures violate retained62 absence; a separate no-six countermodel rejects the structural small-cut shortcut.',
        reference_revision='3db71e0a786a1f19be04c5266fe3d06fed216885',
        retained_count=len(retained), new_graph_inputs=1, new_colouring_enumeration=False,
        interior_degrees_required_by_every_retained_core=sorted(common_degrees),
        all_retained_cores_require_degree_six=True,
        complete_adjacency=True, prescribed_interior_degrees=True,
        cyclic_interior_rotation=True, inner_triangles_facial=True,
        cases=cases, structural_countermodel=countermodel,
        source_sha256={p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in paths},
        limitations=['The existing finite-array construction mirror is not proved equal to Lean here.',
          'On a source with no hexagonal face the retained cores have no occurrence; absence62 alone gives no additional restriction there.',
          'The structural countermodel does not satisfy an asserted least-obstruction or trapped-class hypothesis and does not refute P2.',
          'These inputs do not test the P2 progress implication with all its hypotheses.',
          'No trapped class, universal repair, catalogue removal or kernel saving is claimed.'])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    result = json.loads(json.dumps(replay()))
    if args.check:
        assert result == json.loads(RECEIPT.read_text()), 'Saved structural receipt differs.'
    else:
        RECEIPT.write_text(json.dumps(result, indent=2) + '\n')
    print('P2 structural replay passed: two old inputs excluded; no-six source has an escaping leaf-free twelve-cut junction.')


if __name__ == '__main__':
    main()
