#!/usr/bin/env python3
"""Replay a bounded P2 experiment on an internally six-connected input.

RSST's internal six-connectivity criterion is checked two ways: deleting
short-cycle vertices, and counting vertices on both actual embedded sides.
Literal cyclic stars, the six ordered ports and inverse surgery are checked
before enumerating exterior Kempe classes. Complete current fields, all
three colour pairs and closed components are included.

These are independent program checks, not Lean proofs, a universal P2 law,
or a reduction of the configurations required by the complete proof.
"""
from __future__ import annotations

import argparse
from collections import Counter, deque
import hashlib
import json
import os
from pathlib import Path
import shlex
import subprocess
import tempfile

import networkx as nx

from check_branched_constructor_repair import (
    class_check, data, edge, enumerate_fields, moves,
)
from check_branched_corner_supply import identify
from check_fullerene_l0_contract import words
from fullerene_patch_replacements import replace, reexpand, same_rotation, template

HERE = Path(__file__).resolve().parent
INPUT = HERE / 'p2-internal6-stress-input.json'
RECEIPT = HERE / 'p2-internal6-stress-measurements.json'
BACKEND = HERE / 'p2_kempe_classes.c'


def embedded_faces(graph):
    planar, embedding = nx.check_planarity(graph)
    assert planar
    seen, faces = set(), []
    for v in sorted(graph):
        for w in embedding.neighbors_cw_order(v):
            if (v, w) not in seen:
                faces.append(embedding.traverse_face(v, w, seen))
    assert len(graph) - graph.number_of_edges() + len(faces) == 2
    return embedding, faces


def short_cycles(graph):
    """Each unoriented simple cycle of length three through five, once."""
    for start in sorted(graph):
        def visit(path):
            at = path[-1]
            if len(path) >= 3 and start in graph[at] and path[1] < at:
                yield tuple(path)
            if len(path) < 5:
                for w in sorted(graph[at]):
                    if w > start and w not in path:
                        yield from visit(path + [w])
        yield from visit([start])


def admission_checks(graph):
    """Compare vertex-deletion and embedded-side tests on EVERY short cycle."""
    assert set(graph) == set(range(len(graph)))
    assert graph.number_of_edges() == 3 * len(graph) - 6
    _, faces = embedded_faces(graph)
    assert all(len(f) == len(set(f)) == 3 for f in faces)
    labels = {(v, f[(i + 1) % 3]): k
              for k, f in enumerate(faces) for i, v in enumerate(f)}
    dual = nx.Graph()
    dual.add_nodes_from(range(len(faces)))
    dual.add_edges_from((labels[a, b], labels[b, a]) for a, b in graph.edges())
    rows = [sum(1 << w for w in graph[v]) for v in range(len(graph))]
    whole = (1 << len(graph)) - 1
    cycle_counts, side_counts = Counter(), Counter()
    component_failures, side_failures = [], []
    singleton_fives = 0
    for cycle in short_cycles(graph):
        cycle_counts[len(cycle)] += 1
        left = whole ^ sum(1 << v for v in cycle)
        sizes = []
        while left:
            region = front = left & -left
            while front:
                more = 0
                while front:
                    bit = front & -front
                    front ^= bit
                    more |= rows[bit.bit_length() - 1]
                front = more & left & ~region
                region |= front
            sizes.append(region.bit_count())
            left &= ~region
        sizes.sort()
        component_bad = len(sizes) > 1 and not (
            len(cycle) == 5 and len(sizes) == 2 and sizes[0] == 1)
        singleton_fives += len(cycle) == 5 and len(sizes) == 2 and sizes[0] == 1
        if component_bad:
            component_failures.append({'cycle': list(cycle), 'component_sizes': sizes})

        opened_dual = dual.copy()
        opened_dual.remove_edges_from((labels[a, b], labels[b, a])
                                     for a, b in zip(cycle, cycle[1:] + cycle[:1]))
        regions = list(nx.connected_components(opened_dual))
        assert len(regions) == 2
        interiors = [{v for f in region for v in faces[f]} - set(cycle)
                     for region in regions]
        assert interiors[0].isdisjoint(interiors[1])
        assert interiors[0] | interiors[1] == set(graph) - set(cycle)
        side_sizes = sorted(map(len, interiors))
        side_counts[len(cycle), side_sizes[0]] += 1
        side_bad = side_sizes[0] >= (2 if len(cycle) == 5 else 1)
        if side_bad:
            side_failures.append({'cycle': list(cycle), 'side_vertices': side_sizes})
        assert component_bad == side_bad
    minimum_five = min(dict(graph.degree()).values()) >= 5
    accepted = minimum_five and not component_failures
    assert accepted == (minimum_five and not side_failures)
    return {
        'admitted': accepted,
        'vertices': len(graph), 'edges': graph.number_of_edges(),
        'degree_counts': dict(sorted(Counter(dict(graph.degree()).values()).items())),
        'short_cycles_checked': dict(sorted(cycle_counts.items())),
        'embedded_side_counts': [
            {'length': n, 'smaller_side_vertices': count, 'cycles': total}
            for (n, count), total in sorted(side_counts.items())],
        'allowed_singleton_five_separators': singleton_fives,
        'vertex_deletion_forbidden_cycles': len(component_failures),
        'embedded_forbidden_cycles': len(side_failures),
        'first_forbidden': side_failures[0] if side_failures else None,
    }


def separating_five_control():
    """Glue two punctured icosahedra along their pentagonal holes."""
    graph = nx.icosahedral_graph()
    embedding, _ = embedded_faces(graph)
    boundary = list(embedding.neighbors_cw_order(0))
    assert len(boundary) == 5
    left = {v: i for i, v in enumerate(sorted(set(graph) - {0}))}
    right = {v: left[v] for v in boundary}
    right.update({v: len(left) + i for i, v in enumerate(
        sorted(set(graph) - {0} - set(boundary)))})
    glued = nx.Graph()
    for code in (left, right):
        glued.add_edges_from((code[a], code[b]) for a, b in graph.edges() if a and b)
    assert len(glued) == 17
    return glued


def dual_rotation(graph):
    """Label dual vertices by sorted actual primal triangular faces."""
    _, faces = embedded_faces(graph)
    faces.sort(key=lambda f: tuple(sorted(f)))
    labels = {(v, f[(i + 1) % 3]): k
              for k, f in enumerate(faces) for i, v in enumerate(f)}
    rotation = {k: [labels[f[(i + 1) % 3], v] for i, v in enumerate(f)]
                for k, f in enumerate(faces)}
    _, dual_faces, _ = class_check(rotation)
    assert Counter(map(len, dual_faces)) == Counter(dict(graph.degree()).values())
    primal_face = {}
    for k, face in enumerate(dual_faces):
        common = set.intersection(*(set(faces[v]) for v, _ in face))
        assert len(common) == 1
        primal_face[k] = common.pop()
    assert set(primal_face.values()) == set(graph)
    return rotation, primal_face


def adjacent_sites(rotation, primal_face):
    graph, faces, labels = class_check(rotation)
    seen = set()
    for u, v in sorted(graph.edges()):
        pair = tuple(sorted((labels[u, v], labels[v, u])))
        if pair in seen or any(len(faces[f]) != 5 for f in pair):
            continue
        seen.add(pair)
        inside = {a for f in pair for a, _ in faces[f]}
        assert len(inside) == 8
        assert graph.subgraph(inside).number_of_edges() == 9
        for mirror in (False, True):
            patch = template('L', 0, mirror=mirror)
            reading = identify(rotation, inside, patch['piece'])
            if reading:
                break
        else:
            raise AssertionError('P2 cyclic incidence does not match the literal patch')
        assert len(reading['ordered_ports']) == 6
        exterior = set(rotation) - inside
        assert nx.is_connected(graph.subgraph(exterior))
        smaller, path = replace(rotation, inside, reading, patch)
        small_ports = [(path[v], reading['ordered_ports'][p][1])
                       for p, (v, _) in enumerate(patch['ports'])]
        class_check(smaller)
        rebuilt, rim = reexpand(smaller, path, small_ports, patch)
        relabel = dict(zip(rim, reading['vertices'])) | {v: v for v in exterior}
        assert same_rotation(rotation, {
            relabel[v]: [relabel[w] for w in ws] for v, ws in rebuilt.items()})
        assert len(smaller) + 4 == len(rotation)
        yield {'primal_pair': sorted(primal_face[f] for f in pair),
               'inside': inside, 'ports': reading['ordered_ports'],
               'smaller_rotation': smaller, 'path': path, 'small_ports': small_ports}


def write_instance(rotation, site, destination):
    retained = sorted(set(rotation) - site['inside'])
    index = {v: i for i, v in enumerate(retained)}
    edges = sorted({edge(v, w) for v in retained for w in rotation[v] if w in index})
    assert len(edges) + 6 == (3 * len(retained) + 6) // 2
    rows = [f'6 {len(retained)} {len(edges)}']
    rows += [f'{index[a]} {index[b]}' for a, b in edges]
    rows += [str(index[w]) for _, w in site['ports']]
    destination.write_text('\n'.join(rows) + '\n')


def python_control(site):
    retained, edges, incidence, fixed = data(
        site['smaller_rotation'], site['path'], site['small_ports'])
    states = enumerate_fields(incidence, fixed, len(edges) + 6)
    path_words, rim_words = words()
    unseen, classes, steps = set(states), [], 0
    while unseen:
        start = min(unseen)
        unseen.remove(start)
        queue, reached = deque([start]), set()
        has_path = has_rim = False
        while queue:
            current = queue.popleft()
            reached.add(current)
            has_path |= current[-6:] in path_words
            has_rim |= current[-6:] in rim_words
            for following, _, _, _ in moves(
                    current, retained, edges, site['small_ports'], fixed):
                assert following in states
                steps += 1
                if following in unseen:
                    unseen.remove(following)
                    queue.append(following)
        classes.append({'fields': len(reached), 'meets_path': has_path, 'meets_rim': has_rim})
    return {'palette_normalized_fields': len(states), 'classes': classes,
            'nontrivial_normalized_moves': steps}


def backend_run(executable, instance, cap, labelled=False):
    command = [str(executable), str(instance), str(cap)]
    if labelled:
        command.append('--labelled')
    process = subprocess.run(command, capture_output=True, text=True)
    assert process.returncode in (0, 10), process.stderr
    result = json.loads(process.stdout)
    assert result['complete']
    assert (process.returncode == 10) == bool(result['failed_classes'])
    assert (result['path_words'], result['rim_words'], result['common_words']) == (48, 75, 6)
    return result


def replay():
    source = json.loads(INPUT.read_text())
    graph = nx.Graph()
    graph.add_nodes_from(range(source['triangulation_vertices']))
    graph.add_edges_from(source['triangulation_edges'])
    assert len(graph.edges) == len(source['triangulation_edges'])
    small = nx.icosahedral_graph()
    negative = separating_five_control()
    admission = {name: admission_checks(g) for name, g in (
        ('icosahedron', small), ('degree_eight_control', graph),
        ('separating_five_negative_control', negative))}
    assert admission['icosahedron']['admitted']
    assert admission['degree_eight_control']['admitted']
    bad = admission['separating_five_negative_control']
    assert not bad['admitted'] and bad['first_forbidden']['side_vertices'] == [6, 6]
    rotation, primal_face = dual_rotation(graph)
    sites = list(adjacent_sites(rotation, primal_face))
    assert len(sites) == sum(graph.degree[u] == graph.degree[v] == 5 for u, v in graph.edges())
    selected, = [s for s in sites if s['primal_pair'] == source['selected_adjacent_fives']]
    small_rotation, small_primal = dual_rotation(small)
    small_sites = list(adjacent_sites(small_rotation, small_primal))
    assert len(small_sites) == 30
    control = small_sites[0]
    python = python_control(control)
    with tempfile.TemporaryDirectory(prefix='p2-internal-six-') as directory:
        directory = Path(directory)
        executable = directory / 'p2_kempe_classes'
        compiler = shlex.split(os.environ.get('CC', 'cc'))
        assert compiler
        subprocess.run([*compiler, '-std=c99', '-O2', '-Wall', '-Wextra', '-Werror',
                        '-pedantic', str(BACKEND), '-o', str(executable)], check=True)
        control_input = directory / 'control.txt'
        selected_input = directory / 'selected.txt'
        write_instance(small_rotation, control, control_input)
        write_instance(rotation, selected, selected_input)
        normal = backend_run(executable, control_input, 1000)
        labelled = backend_run(executable, control_input, 1000, labelled=True)
        assert normal['fields'] == python['palette_normalized_fields'] == 24
        assert labelled['fields'] == 6 * normal['fields'] == 144
        assert normal['classes'] == labelled['classes'] == len(python['classes']) == 1
        assert normal['nontrivial_moves'] == python['nontrivial_normalized_moves'] == 148
        assert labelled['component_moves'] == 6 * normal['component_moves']
        assert labelled['path_fields'] == 6 * normal['path_fields']
        assert labelled['rim_fields'] == 6 * normal['rim_fields']
        capped = subprocess.run([str(executable), str(control_input), '1'],
                                capture_output=True, text=True)
        assert capped.returncode == 2 and not capped.stdout
        exact = backend_run(executable, selected_input, 500000)
    assert exact['fields'] == 84214 and exact['component_moves'] == 934208
    assert exact['classes'] == 1 and exact['failed_classes'] == 0
    auxiliary = graph.copy()
    auxiliary.remove_nodes_from(source['selected_adjacent_fives'])
    dependencies = [Path(__file__).name, BACKEND.name, INPUT.name,
                    'check_branched_constructor_repair.py', 'check_branched_corner_supply.py',
                    'check_fullerene_l0_contract.py', 'fullerene_patch_replacements.py',
                    'check_stopped_residual_corridor.py', 'check_stopped_six_port_geometry.py',
                    'check_stopped_row_c32_selector.py']
    return {
        'schema': 1,
        'evidence': 'Independent finite program replay; no Lean P2 or coverage theorem.',
        'scope': 'All short cycles and all P2 geometries in one input; exact Kempe classes at one selected site.',
        'sources': [
            {'work': 'Robertson, Sanders, Seymour and Thomas, The Four-Colour Theorem (1997)',
             'location': 'Section 2: internal six-connectivity',
             'url': 'https://thomas.math.gatech.edu/PAP/fc.pdf'},
            {'work': 'Brinkmann, Goedgebeur and McKay, The Generation of Fullerenes',
             'location': 'arXiv:1207.7010v2, Figures 1 and 2; following Hasheminezhad, Fleischner and McKay (2008)',
             'url': 'https://arxiv.org/abs/1207.7010v2'}],
        'admission': admission,
        'geometry': {'source_cubic_vertices': len(rotation),
                     'source_face_counts': admission['degree_eight_control']['degree_counts'],
                     'recognized_p2_sites': len(sites),
                     'all_complete_rotations_roundtrip': True,
                     'all_exteriors_connected': True,
                     'strict_vertex_decrease_per_site': 4,
                     'selected_primal_pair': source['selected_adjacent_fives'],
                     'selected_smaller_cubic_vertices': len(selected['smaller_rotation']),
                     'selected_exterior_vertices': exact['exterior_vertices'],
                     'selected_vertex_four_core_size': len(nx.k_core(auxiliary, 4))},
        'normalization_control': {'python': python, 'c_normalized': normal,
                                  'c_labelled': labelled, 'incomplete_cap_rejected': True},
        'selected_exterior': exact,
        'limitations': ['Only one of the 25 admitted P2 sites has its colouring classes enumerated.',
                        'One observed exterior class does not prove classwise repair in other exteriors.',
                        'No universal repair, configuration removal or kernel-cost saving is claimed.'],
        'source_sha256': {name: hashlib.sha256((HERE / name).read_bytes()).hexdigest()
                          for name in dependencies},
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true', help='compare the complete replay with its receipt')
    arguments = parser.parse_args()
    result = replay()
    # JSON normalizes integer dictionary keys in the same way as the saved receipt.
    result = json.loads(json.dumps(result))
    if arguments.check:
        assert result == json.loads(RECEIPT.read_text()), 'receipt differs from the complete replay'
        print('P2 internal-six admission, geometry and exact selected-class replay passed.')
    else:
        RECEIPT.write_text(json.dumps(result, indent=2) + '\n')
        print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
