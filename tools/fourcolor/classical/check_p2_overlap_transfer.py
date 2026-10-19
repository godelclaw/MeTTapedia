"""Refute fixed-exterior transfer between two actual overlapping P2 sites.

One preserved complete source field fixes six common contacts. Each of the
four valid readings at the second site leaves a pentagonal cycle with one
attached leaf. Its forced cycle potentials exhaust the four-element colour
group, so every initial cycle colour forces a zero edge. This is a short
flow obstruction, not a colouring-class or history search. Native geometry
and these equations are independent program checks, not Lean theorems.
"""
from pathlib import Path
import argparse
import hashlib
from itertools import permutations
import json

import networkx as nx

from check_branched_constructor_repair import class_check, edge, expanded_layout, insert, old_path_field
from check_p2_defect_relocation import reduce_at, vector, integers
from check_p2_internal_six import admission_checks
from check_p2_structural_inputs import occurrence, patterns
from fullerene_patch_replacements import reexpand, same_rotation

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
INPUT = HERE / 'l0-source-parity-return-input.json'
SOURCE = ROOT / 'lean/mettapedia/Mettapedia/GraphTheory/FourColor/L0SourceParityReturnObstruction.lean'
RECEIPT = HERE / 'p2-overlap-transfer-measurements.json'
STARS = [[7, 8, 1], [0, 2, 5], [1, 9, 3], [2, 10, 4],
         [3, 11, 5], [4, 6, 1], [5, 12, 7], [6, 13, 0]]
OWNERS = (0, 2, 3, 4, 6, 7)


def cyclic_equal(first, second):
    return any(first == second[i:] + second[:i] for i in range(len(second)))


def readings(rotation, inside):
    """All four isomorphisms, with every cyclic star and inverse checked."""
    template = nx.Graph((v, w) for v, ns in enumerate(STARS) for w in ns if w < 8)
    native = nx.Graph((v, w) for v in sorted(inside) for w in rotation[v] if w in inside)
    result = []
    for mapping in nx.algorithms.isomorphism.GraphMatcher(template, native).isomorphisms_iter():
        ports = []
        for owner in OWNERS:
            outside = [w for w in rotation[mapping[owner]] if w not in inside]
            assert len(outside) == 1
            ports.append((mapping[owner], outside[0]))
        for mirror in (False, True):
            good = True
            for v, ns in enumerate(STARS):
                star = [mapping[w] if w < 8 else ports[w-8][1] for w in ns]
                if mirror:
                    star = star[::-1]
                good &= cyclic_equal(star, rotation[mapping[v]])
            if not good:
                continue
            reading = dict(vertices=[mapping[v] for v in range(8)], ordered_ports=ports)
            smaller, path, small_ports = reduce_at(rotation, reading, mirror)
            # This inverse checks incidence and rotation without assuming that
            # the smaller map is itself a fullerene.
            rebuilt, vertices = reexpand(smaller, path, small_ports,
                dict(layout=expanded_layout(path, small_ports), mirror=not mirror))
            class_check(rebuilt)
            relabel = dict(zip(vertices, reading['vertices']))
            relabel.update({v: v for v in set(rotation)-inside})
            assert same_rotation(rotation, {relabel[v]: [relabel[w] for w in ns]
                                            for v, ns in rebuilt.items()})
            result.append((reading, mirror, smaller, path, small_ports))
    assert len(result) == 4
    return result


def cycle_obstruction(rotation, local_vertices, boundary_edges, word):
    """Vertex XOR equations rule out every nonzero initial cycle colour."""
    local_graph = nx.Graph()
    local_graph.add_nodes_from(sorted(local_vertices))
    local_graph.add_edges_from(sorted({edge(v, w) for v in local_vertices
                                      for w in rotation[v] if w in local_vertices}))
    cycle, = nx.cycle_basis(local_graph)
    assert len(cycle) == 5 and len(local_vertices) == 6
    leaf, = local_vertices-set(cycle)
    assert local_graph.degree(leaf) == 1
    contact = {edge(*e): c for e, c in zip(boundary_edges, word)}
    leaf_colours = [contact[edge(leaf, w)] for w in rotation[leaf] if w not in local_vertices]
    assert len(leaf_colours) == 2 and leaf_colours[0] != leaf_colours[1]
    leaf_flow = leaf_colours[0] ^ leaf_colours[1]
    spokes = []
    for v in cycle:
        extra, = [w for w in rotation[v] if w not in cycle]
        spokes.append(leaf_flow if extra == leaf else contact[edge(v, extra)])
    partial = [0]
    for colour in spokes:
        partial.append(partial[-1] ^ colour)
    assert partial[-1] == 0 and set(partial) == {0, 1, 2, 3}
    zeros = []
    for initial in (1, 2, 3):
        j = partial.index(initial)-1
        assert 0 <= j < 5 and initial ^ partial[j+1] == 0
        zeros.append(dict(initial_colour=initial,
                          forced_zero_edge=edge(cycle[j], cycle[(j+1) % 5])))
    return dict(cycle=cycle, leaf=leaf, leaf_contact_colours=leaf_colours,
                forced_spokes=spokes, partial_potentials=partial,
                every_nonzero_initial_colour_forces_zero=zeros)


def replay():
    raw = json.loads(INPUT.read_text())
    rotation = {int(v): ns for v, ns in raw['larger_rotation'].items()}
    smaller = {int(v): ns for v, ns in raw['smaller_rotation'].items()}
    _, faces, labels = class_check(rotation)
    layout = expanded_layout(raw['path'], raw['ports'])
    rebuilt, vertices = insert(smaller, raw['path'], raw['ports'], layout)
    assert rebuilt == rotation
    first_core = set(vertices)
    first_pair = {f for f, walk in enumerate(faces) if all(v in first_core for v, _ in walk)}
    assert first_pair == {31, 32}
    second_pair = {31, 26}
    assert all(len(faces[f]) == 5 for f in first_pair | second_pair)
    second_core = {v for f in second_pair for v, _ in faces[f]}
    union = first_core | second_core
    assert len(first_core) == len(second_core) == 8
    assert len(union) == 10 and len(first_core & second_core) == 6
    boundary = sorted((v, w) for v in union for w in rotation[v] if w not in union)
    assert len(boundary) == 6
    first_ports = [(vertices[layout[1][p]], w) for p, (_, w) in enumerate(raw['ports'])]
    first_seams = dict(zip(first_ports, map(tuple, raw['ports'])))
    initial = tuple(raw['initial_field'])
    first_switch = set(raw['return_history'][0]['chain'])
    field = tuple(3-c if i in first_switch else c for i, c in enumerate(initial))
    assert field[-6:] == (1, 3, 3, 2, 1, 2)
    # Read back the same full exterior assignment already present in Lean.
    assert integers(vector(SOURCE.read_text(), 'a1')) == [c-1 for c in field]
    whole = dict(zip(map(tuple, raw['exterior_edges']), field))
    whole.update(old_path_field(raw['path'], raw['ports'], field[-6:]))
    assert all({whole[edge(v, w)] for w in ns} == {1, 2, 3}
               for v, ns in smaller.items())
    word = tuple(whole[edge(*first_seams.get(e, e))] for e in boundary)
    assert word == (3, 1, 3, 2, 1, 2)
    cases = []
    for reading, mirror, target, path, ports in readings(rotation, second_core):
        seams = dict(zip(map(tuple, reading['ordered_ports']), ports))
        native_boundary = [seams.get(e, e) for e in boundary]
        local = (union-second_core) | set(path)
        assert len(target) == len(smaller) == 58 < len(rotation) == 62
        cut = {edge(v, w) for v in local for w in target[v] if w not in local}
        assert cut == set(map(lambda e: edge(*e), native_boundary))
        for palette in permutations((1, 2, 3)):
            renamed = tuple(palette[c-1] for c in word)
            cycle_obstruction(target, local, native_boundary, renamed)
        cases.append(dict(reading=reading, mirror=mirror,
                          target_minimum_face_length=min(map(len, class_check(target)[1])),
                          obstruction=cycle_obstruction(target, local, native_boundary, word)))
    ambient = {f: [labels[w, v] for v, w in walk] for f, walk in enumerate(faces)}
    admission = admission_checks(nx.Graph((v, w) for v, ns in ambient.items() for w in ns))
    assert admission['admitted'] and occurrence(patterns()[3], ambient) is not None
    dependencies = [Path(__file__), INPUT, SOURCE,
        HERE/'check_branched_constructor_repair.py', HERE/'check_p2_defect_relocation.py',
        HERE/'fullerene_patch_replacements.py', HERE/'check_p2_internal_six.py',
        HERE/'check_p2_structural_inputs.py', HERE/'check_stopped_residual_corridor.py',
        ROOT/'lean/fourcolor-classical/MettapediaFourColor/P2Replay62Base.lean']
    return dict(classification='Independent physical failure of fixed-common-exterior overlap transfer',
        source_vertices=62, smaller_vertices=58, minimum_original_face_length=min(map(len, faces)),
        original_internal_six=admission['admitted'], original_retained62_absence=False,
        original_global_minimum=False, original_trapped_class=False,
        old_pair=sorted(first_pair), new_pair=sorted(second_pair),
        overlapping_core_vertices=6, union_vertices=10, common_contacts=6,
        proper_complete_source_field_read_back=True, common_boundary_edges=boundary,
        shared_boundary_word=word, global_palette_renamings_checked=6,
        every_valid_target_reading_checked=True, target_readings=cases,
        failure='A supplied overlapping P2 site does not always admit transfer while the complete common exterior field is fixed',
        changed_common_exterior_or_minimum_constrained_transfer_refuted=False,
        candidate_status='STOPPED: unconditional fixed-exterior overlap transfer',
        P2_proved=False, P2_refuted=False, new_graph_inputs=0,
        colouring_class_or_history_search=False, target_colouring_enumeration=False,
        verification='XOR vertex equations and five cycle edges per reading; every cycle potential forces a zero edge',
        evidence='Independent exact program checks; no new Lean result claimed',
        source_sha256={str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
                       for p in dependencies})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    actual = json.loads(json.dumps(replay()))
    if args.check:
        assert actual == json.loads(RECEIPT.read_text())
    else:
        RECEIPT.write_text(json.dumps(actual, indent=2)+'\n')
    print('P2 overlap transfer: all four actual readings force a zero cycle edge; fixed-exterior supplier stopped.')


if __name__ == '__main__':
    main()
