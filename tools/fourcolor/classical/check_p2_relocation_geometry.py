"""Replay boundary curvature for preserved P2 escape regions.

This checks facial incidence, not Kempe-class connectivity or repair.
The disk identity is already proved in PlanePatchCurvature.Patch.curvature_eq.
The program instances and their geometric admission remain independent
computational evidence, not new Lean minimal-counterexample instances.
"""
from collections import Counter
from pathlib import Path
import argparse
import hashlib
import json

import networkx as nx

from check_branched_constructor_repair import class_check, edge, old_path_field
from check_l0_facial_history_obstruction import components
from check_p2_internal_six import admission_checks, adjacent_sites, dual_rotation, short_cycles
from check_p2_structural_inputs import occurrence, patterns

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
RECEIPT = HERE / 'p2-relocation-geometry-measurements.json'
NATIVE = HERE / 'l0-source-parity-return-input.json'
STRUCTURAL = HERE / 'p2-hexagon-free-junction-input.json'


def geometry(rotation):
    _, faces, labels = class_check(rotation)
    assert all(len({v for v, _ in face}) == len(face) for face in faces)
    edges = sorted({edge(v, w) for v, ns in rotation.items() for w in ns})
    ends = [(labels[v, w], labels[w, v]) for v, w in edges]
    dual = nx.Graph()
    dual.add_nodes_from(range(len(faces)))
    dual.add_edges_from(ends)
    return dict(faces=faces, labels=labels, edges=edges, ends=ends, dual=dual)


def sides(g, cycle):
    dual = nx.Graph()
    dual.add_nodes_from(g['dual'])
    dual.add_edges_from(ends for i, ends in enumerate(g['ends']) if i not in cycle)
    result = [set(s) for s in nx.connected_components(dual)]
    assert len(result) == 2
    assert all({i for i, (a, b) in enumerate(g['ends'])
                if (a in s) != (b in s)} == cycle for s in result)
    return result


def region(g, selected, k=None, y=None):
    selected = set(selected)
    internal_edges = [i for i, ends in enumerate(g['ends']) if set(ends) & selected]
    boundary = {i for i in internal_edges if len(set(g['ends'][i]) & selected) == 1}
    patch = nx.Graph(g['edges'][i] for i in internal_edges)
    contour = nx.Graph(g['edges'][i] for i in boundary)
    assert nx.is_connected(patch)
    assert all(d in (2, 3) for _, d in patch.degree())
    assert all(d == 2 for _, d in contour.degree())
    loops = nx.cycle_basis(contour)
    assert sum(map(len, loops)) == len(boundary)
    n2 = sum(d == 2 for _, d in patch.degree())
    assert all(v in contour for v, d in patch.degree() if d == 2)
    n3 = len(contour) - n2
    chi = len(patch) - len(internal_edges) + len(selected)
    curvature = sum(6 - len(g['faces'][f]) for f in selected)
    assert chi == 2 - len(loops)
    assert curvature == 6 * chi - n2 + n3
    pentagons = {f for f in selected if len(g['faces'][f]) == 5}
    pairs = sorted(sorted((a, b)) for a, b in g['ends']
                   if a in pentagons and b in pentagons)
    result = dict(faces=sorted(selected),
        face_lengths=dict(Counter(len(g['faces'][f]) for f in selected)),
        vertices=len(patch), edges=len(internal_edges),
        boundary_edges=len(boundary), boundary_cycles=len(loops),
        euler_characteristic=chi, n2=n2, n3=n3, curvature=curvature,
        adjacent_pentagon_pairs=pairs)
    if k is not None:
        assert boundary <= k | y
        for c in (k, y):
            circuit = nx.Graph(g['edges'][i] for i in c)
            assert nx.is_connected(circuit) and all(d == 2 for _, d in circuit.degree())
        lookup = {e: i for i, e in enumerate(g['edges'])}
        assert len(loops) == 1
        cycle = loops[0]
        ordered = [lookup[edge(v, cycle[(j+1) % len(cycle)])]
                   for j, v in enumerate(cycle)]
        signature = ['both' if i in k & y else 'K' if i in k else 'Y'
                     for i in ordered]
        unique = [s for s in signature if s != 'both']
        changes = sum(s != unique[(j+1) % len(unique)] for j, s in enumerate(unique))
        result.update(boundary_edge_order=ordered, boundary_cycle_signature=signature,
            two_simple_boundary_arcs_cover=changes == 2,
            additional_shared_boundary_edges=len(boundary & k & y))
    return result


def component(field, g, pair, seed):
    chosen, = [set(c) for c in components(field, list(map(set, g['edges'])), pair)
               if seed in c]
    return chosen


def native():
    raw = json.loads(NATIVE.read_text())
    old = {int(v): ns for v, ns in raw['smaller_rotation'].items()}
    larger = {int(v): ns for v, ns in raw['larger_rotation'].items()}
    g, original = geometry(old), geometry(larger)
    admission = admission_checks(original['dual'])
    assert admission['admitted'] and min(map(len, original['faces'])) >= 5
    ambient = {f: [original['labels'][b, a] for a, b in walk]
               for f, walk in enumerate(original['faces'])}
    assert occurrence(patterns()[3], ambient) is not None
    lookup = {e: i for i, e in enumerate(g['edges'])}
    ports = [edge(*p) for p in raw['ports']]
    base, = set(g['ends'][lookup[ports[2]]]) & set(g['ends'][lookup[ports[3]]])
    core = {g['labels'][a, b] for a in raw['path'] for b in old[a]}
    first = raw['return_history'][0]
    initial = tuple(raw['initial_field'])
    partner = tuple(3-c if i in first['chain'] else c for i, c in enumerate(initial))
    original_faces = {frozenset(face): f for f, face in enumerate(original['faces'])}
    cases = []
    for phase, pair, seed in ((0, (2, 3), 0), (1, (1, 3), 0), (1, (2, 3), 3)):
        current = (initial, partner)[phase]
        values = dict(zip(map(tuple, raw['exterior_edges']), current))
        values.update(old_path_field(raw['path'], raw['ports'], current[-6:]))
        field = tuple(values[e] for e in g['edges'])
        assert all({field[lookup[edge(v, w)]] for w in ns} == {1, 2, 3}
                   for v, ns in old.items())
        k = component(field, g, (1, 2), lookup[ports[0]])
        y = component(field, g, pair, lookup[tuple(raw['exterior_edges'][seed])])
        assert k & y and not y & {lookup[p] for p in ports}
        a, = [s for s in sides(g, k) if base not in s]
        f, = [s for s in sides(g, y) if not s & core]
        assert not f <= a
        disks = []
        for selected in nx.connected_components(g['dual'].subgraph(a & f)):
            r = region(g, selected, k, y)
            images = {original_faces[frozenset(g['faces'][s])] for s in selected}
            same = region(original, images)
            assert same['face_lengths'] == r['face_lengths']
            assert same['curvature'] == r['curvature']
            assert same['adjacent_pentagon_pairs'] == []
            r['unchanged_original_faces'] = sorted(images)
            disks.append(r)
        cases.append(dict(phase=phase, exchange_pair=pair,
            marked_faces=len(a), exchange_faces=len(f),
            overlap_disks=sorted(disks, key=lambda r: r['faces']),
            original_internal_six=admission, retained_index_3_present=True,
            retained62_absence=False, whole_class_minimum=False,
            globally_minimum_P2_witness=False, trapped_class=False))
    assert all(not r['adjacent_pentagon_pairs'] for c in cases for r in c['overlap_disks'])
    return cases


def structural():
    raw = json.loads(STRUCTURAL.read_text())
    tri = nx.Graph()
    tri.add_nodes_from(range(raw['triangulation_vertices']))
    tri.add_edges_from(raw['triangulation_edges'])
    admission = admission_checks(tri)
    assert admission['admitted']
    assert Counter(dict(tri.degree()).values()) == {5: 52, 8: 20}
    retained = patterns()
    assert len(retained) == 62
    assert all(any(len(p['rotation'][v]) == 6 for v in p['inner'])
               for p in retained.values())
    rotation, primal_face = dual_rotation(tri)
    g = geometry(rotation)
    colours = raw['vertex_colours']
    assert all(colours[a] != colours[b] for a, b in tri.edges())
    field = tuple(colours[primal_face[g['labels'][a, b]]] ^
                  colours[primal_face[g['labels'][b, a]]] for a, b in g['edges'])
    lookup = {e: i for i, e in enumerate(g['edges'])}
    assert all({field[lookup[edge(v, w)]] for w in ns} == {1, 2, 3}
               for v, ns in rotation.items())
    k = component(field, g, tuple(raw['marked_pair']), raw['marked_component_seed'])
    y = component(field, g, tuple(raw['exchange_pair']), raw['exchange_component_seed'])
    assert k & y
    a = min(sides(g, k), key=lambda s: (len(s), sorted(s)))
    assert all(not f <= a for f in sides(g, y))
    whole = region(g, a)
    assert whole['face_lengths'] == {5: 4, 8: 1}
    assert whole['curvature'] == 2 and whole['adjacent_pentagon_pairs'] == [[9, 10]]
    shared_pair_edge, = [i for i, ends in enumerate(g['ends']) if set(ends) == {9, 10}]
    assert shared_pair_edge in y
    target = sorted(primal_face[f] for f in (9, 10))
    site = next(s for s in adjacent_sites(rotation, primal_face) if s['primal_pair'] == target)
    actual_dual_rotation = {f: [g['labels'][b, a] for a, b in walk]
                            for f, walk in enumerate(g['faces'])}
    diamond = next(dict(central=f, neighbours=ns[i:i+3])
        for f, neighbours in actual_dual_rotation.items() if len(neighbours) == 5
        for ns in (neighbours+neighbours,) for i in range(5)
        if all(len(g['faces'][n]) == 5 for n in ns[i:i+3]))
    source = nx.Graph(g['edges'])
    assert not any(len(c) < 5 for c in short_cycles(source))
    disks = []
    for f in sides(g, y):
        for selected in nx.connected_components(g['dual'].subgraph(a & f)):
            r = region(g, selected, k, y)
            assert len(selected) == 1 and not r['adjacent_pentagon_pairs']
            disks.append(r)
    assert any(r['two_simple_boundary_arcs_cover'] and r['curvature'] == 1 for r in disks)
    return dict(cubic_vertices=len(rotation), internal_six=admission,
        no_hexagons=True, retained62_absence=True,
        reason_for_absence='Every decoded retained core requires an internal degree-six vertex.',
        marked_region=whole, overlap_disks=disks,
        marked_P2_pair_straddles_exchange_boundary=True,
        crossing_site=dict(original_dual_vertices=target,
            inside_vertices=sorted(site['inside']), ordered_ports=site['ports'],
            smaller_vertices=len(site['smaller_rotation']),
            complete_cyclic_reading_and_inverse_checked=True,
            vertex_decrease=len(rotation)-len(site['smaller_rotation']),
            transported_colouring_supplied=False, marked_rank_decrease_supplied=False),
        minimum_over_sides_of_this_fixed_cycle_only=True,
        whole_class_minimum=False, globally_minimum_P2_witness=False,
        canonical_L0_packet=False, trapped_class=False,
        all_previously_proved_family_exclusions=False,
        existing_four_pentagon_family_hypotheses=dict(
            girth_at_least_five=True, central_face=diamond['central'],
            three_consecutive_pentagonal_neighbours=diamond['neighbours']),
        scope='No overlap disk contains a P2 site; one site exists across the exchange boundary. The source is colourable and has other reducible patches.')


def replay():
    files = [Path(__file__), NATIVE, STRUCTURAL,
        HERE / 'check_branched_constructor_repair.py',
        HERE / 'check_stopped_residual_corridor.py',
        HERE / 'check_stopped_six_port_geometry.py',
        HERE / 'check_l0_facial_history_obstruction.py',
        HERE / 'check_p2_structural_inputs.py', HERE / 'check_p2_internal_six.py',
        HERE / 'check_branched_corner_supply.py', HERE / 'fullerene_patch_replacements.py',
        HERE / 'configuration_map_isomorphism.py', HERE.parent / 'classical_source_inventory.py',
        ROOT / 'lean/externals/fourcolor/FourColor/Configurations.lean',
        ROOT / 'lean/fourcolor-classical/MettapediaFourColor/P2Replay62Base.lean']
    files += [ROOT / 'lean/mettapedia/Mettapedia/GraphTheory/FourColor' / (name+'.lean')
              for name in ('PlanePatchCurvature', 'L0EndPortRigidity', 'PentagonalDiamondGeometry')]
    return dict(classification='Independent exact geometry replay; no new Lean statement.',
        disk_formula='sum(6-length(face)) = 6 - n2 + n3',
        failed_structural_implication='Internal-six, minimum face five, retained62 absence and an essential escape force a P2 site contained in one overlap disk.',
        boundary_term_not_supplied='No bound forcing 6-n2+n3 to be positive; positive curvature does not force adjacent pentagons.',
        transport_obstruction='Filling the old rim while preserving its four canonical middle colours is impossible; moving to a disjoint site does not remove that local constraint.',
        transport_proof='L0EndPortRigidity.proper_rechoice_not_ready; no new proof or universal relocation supplied.',
        native=native(), structural=structural(), new_graphs=0,
        colouring_or_class_or_history_search=False, P2_proved=False, P2_refuted=False,
        full_minimum_implication_tested=False,
        source_sha256={str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
                       for p in files})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    result = json.loads(json.dumps(replay()))
    if args.check:
        assert result == json.loads(RECEIPT.read_text()), 'Relocation geometry receipt differs.'
    else:
        RECEIPT.write_text(json.dumps(result, indent=2) + '\n')
    print('P2 relocation geometry: PASS; single-disk site supply fails under the stated structural hypotheses; P2 remains open.')


if __name__ == '__main__':
    main()
