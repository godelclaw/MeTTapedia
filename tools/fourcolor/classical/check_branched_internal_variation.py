#!/usr/bin/env python3
"""Test internally varying branched constructors on complete cubic rotations.

The small domains are B(1,0), B(0,1) on C20 and B(1,1) on the preserved
26-vertex control. Every recognized insertion and every permitted smaller
colouring are checked. Independent mixed-diamond recognition and subsequent
square/triangle geometry are tested separately. These are finite program
checks, not Lean family supply or a general normalization theorem.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path

import networkx as nx

from check_branched_constructor_repair import (
    C20_ROTATION, HERE, audit_case, class_check, expanded_layout, insert,
    occurrences, rotation_hash,
)
from check_branched_corner_supply import identify, template
from check_branched_square_continuation import normalize, path_replace


def terminal_kind(rotation):
    graph, faces, _ = class_check(rotation)
    counts = Counter(map(len, faces))
    if len(rotation) == 4 and counts == {3: 4}:
        assert nx.is_isomorphic(graph, nx.complete_graph(4))
        return 'tetrahedron'
    if len(rotation) == 8 and counts == {4: 6}:
        assert nx.is_isomorphic(graph, nx.cubical_graph())
        return 'cube'
    if set(counts) <= {5, 6}:
        return 'pentagonal/hexagonal residual'
    return 'unresolved residual'


def mixed_continuations(rotation, new_vertices, piece):
    _, faces, labels = class_check(rotation)
    result = []
    for face_index, face in enumerate(faces):
        if len(face) != 5:
            continue
        for offset in range(5):
            neighbors = [faces[labels[face[(offset+a) % 5][::-1]]]
                         for a in range(3)]
            if list(map(len, neighbors)) != [5, 6, 5]:
                continue
            inside = {v for f in [face]+neighbors for v, _ in f}
            # The reduction must consume the constructed interior, rather
            # than merely rediscover an unrelated old exterior occurrence.
            overlap = len(inside & set(new_vertices))
            if len(inside) != 13 or overlap < 5:
                continue
            reading = identify(rotation, inside, piece)
            if reading is None:
                continue
            smaller = path_replace(rotation, inside, reading)
            final, steps = normalize(smaller)
            result.append(dict(
                central_face_index=face_index, neighbor_offset=offset,
                constructed_vertices_consumed=overlap,
                complete_reading=reading,
                vertex_counts=[len(rotation), len(smaller)] +
                    [s['vertices_after'] for s in steps],
                normalization_steps=steps,
                terminal=terminal_kind(final), terminal_rotation=final,
            ))
    return result


def replay():
    c20 = {v: list(ns) for v, ns in enumerate(C20_ROTATION)}
    first = json.loads((HERE/'branched-constructor-repair-replay.json').read_text())['cases'][0]
    c26, _ = insert(c20, first['old_path'], first['ordered_ports'],
                    expanded_layout(first['old_path'], first['ordered_ports']))
    assert rotation_hash(c26) == first['target_rotation_sha256']
    piece = template('MixedDiamondTangle', 32, 7)
    results = []
    for i, j, source in [(1, 0, c20), (0, 1, c20), (1, 1, c26)]:
        sites = occurrences(source, set(), i, j)
        totals = Counter()
        terminals = Counter()
        outcomes = Counter()
        hashes = []
        sample = None
        for path, ports, layout in sites:
            record, target, rim, _ = audit_case(source, path, ports, layout)
            closures = mixed_continuations(target, rim, piece)
            supported = [c for c in closures if c['terminal'] != 'unresolved residual']
            totals['insertions'] += 1
            totals['permitted_fields_modulo_palette'] += record['permitted_smaller_fields_modulo_palette']
            totals['permitted_fields_all_six_palettes'] += record['verified_smaller_fields_including_all_six_palettes']
            totals['maximum_switches'] = max(totals['maximum_switches'], record['maximum_component_switches'])
            totals['insertions_with_supported_continuation'] += bool(supported)
            totals['complete_mixed_occurrences'] += len(closures)
            for closure in closures:
                terminals[closure['terminal']] += 1
            outcomes[str((record['permitted_smaller_fields_modulo_palette'],
                          record['maximum_component_switches']))] += 1
            hashes.append(record['target_rotation_sha256'])
            if sample is None:
                chosen = supported[0] if supported else (closures[0] if closures else None)
                sample = dict(constructor=record, continuation=chosen)
        assert totals['insertions'] == len(sites) > 0
        assert totals['insertions_with_supported_continuation'] == len(sites), (i, j, totals)
        assert totals['maximum_switches'] <= 3
        results.append(dict(
            parameters=[i, j], source_vertices=len(source),
            target_vertices=len(source)+2*(i+j)+6,
            interior_vertices=4*(i+j)+12, ordered_ports=2*(i+j)+8,
            retained_chords=i+j+2, totals=dict(totals),
            continuation_terminals=dict(terminals),
            colouring_outcomes=dict(outcomes),
            source_rotation_sha256=rotation_hash(source),
            target_rotation_hash_list_sha256=hashlib.sha256('\n'.join(hashes).encode()).hexdigest(),
            sample=sample,
        ))
    scripts = ['check_branched_internal_variation.py',
               'check_branched_constructor_repair.py', 'check_branched_corner_supply.py',
               'check_branched_square_continuation.py', 'check_stopped_residual_corridor.py']
    return dict(
        scope='Complete finite program checks on three internally varying constructor domains; no unbounded Lean supply or normalization theorem.',
        source='Brinkmann, Goedgebeur and McKay, The Generation of Fullerenes, arXiv:1207.7010v2, Figures 1 and 2.',
        source_url='https://arxiv.org/abs/1207.7010v2',
        scripts_sha256={s: hashlib.sha256((HERE/s).read_bytes()).hexdigest() for s in scripts},
        cases=results,
        total_insertions=sum(r['totals']['insertions'] for r in results),
        total_verified_smaller_fields=sum(r['totals']['permitted_fields_all_six_palettes'] for r in results),
        lean_triangle_contract='FacialTriangleContraction.every_smaller_input and smaller_class',
        lean_square_contract='GoertzelV24FacialSquareReconstruction.every_smaller_input',
        retained_obligations=[
            'Certify constructor recognition and geometric guards in Lean.',
            'Derive a general continuation or native-base theorem on an unbounded internally varying domain.',
            'Square class preservation and fixture-to-theorem transport remain separate from the finite checks.',
        ],
        catalogue_entries_removed=0,
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    result = json.loads(json.dumps(replay()))
    receipt = HERE/'branched-internal-variation-replay.json'
    if args.check:
        assert result == json.loads(receipt.read_text())
    else:
        receipt.write_text(json.dumps(result, indent=2)+'\n')
    for case in result['cases']:
        print('B%s: %s insertions, %s smaller colourings, %s continued' %
              (tuple(case['parameters']), case['totals']['insertions'],
               case['totals']['permitted_fields_all_six_palettes'],
               case['totals']['insertions_with_supported_continuation']))


if __name__ == '__main__':
    main()
