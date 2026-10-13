#!/usr/bin/env python3
"""Replay a physical obstruction to defect-monotone L0 repair.

Three explicit fields and their palette permutations are closed under every
current component-union phase that does not increase total defects.
None extends through the rim.
An unrestricted two-component history reconstructs both literal endpoints.
This finite invariant checks all history lengths without a colouring census.
The global L0 class-intersection contract is not refuted.
"""
from __future__ import annotations

import argparse
import ast
from collections import Counter, deque
import hashlib
from itertools import permutations
import json
from pathlib import Path
import re

import networkx as nx

import check_l0_defect_selector as native

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]


def replay(fixture):
    source_path = HERE / 'l0-neutral-minimum-input.json'
    assert hashlib.sha256(source_path.read_bytes()).hexdigest() == fixture['source_sha256']
    source = json.loads(source_path.read_text())
    rotation = {int(v): list(ws) for v, ws in source['smaller_rotation'].items()}
    larger = {int(v): list(ws) for v, ws in source['larger_rotation'].items()}
    path, ports = source['path'], [tuple(p) for p in source['ports']]
    assert native.ordered_ports(rotation, path) == ports
    assert [path.index(v) for v, _ in ports] == [0, 2, 3, 3, 1, 0]
    layout = native.expanded_layout(path, ports)
    decoded_larger, vertices = native.insert(rotation, path, ports, layout)
    assert decoded_larger == larger
    geometry = []
    for r in (rotation, larger):
        graph, faces, _ = native.class_check(r)
        counts = Counter(map(len, faces))
        assert set(counts) <= {5, 6} and counts[5] == 12
        assert nx.node_connectivity(graph) == 3
        geometry.append({'vertices': len(r), 'face_counts': dict(counts),
                         'vertex_connectivity': 3})
    retained, edges, incidence, _ = native.data(rotation, path, ports)
    _, labels, outer = native.open_geometry(rotation, retained, ports)
    shore = {e for e, (u, v) in enumerate(edges)
             if outer in (labels[u, v], labels[v, u])}
    representatives = [tuple(s) for s in fixture['representatives']]
    lean_path = REPO / 'lean/mettapedia/Mettapedia/GraphTheory/FourColor/L0DefectMonotoneTrap.lean'
    lean = lean_path.read_text()

    def literal(name):
        found = re.search(r'\bdef ' + name + r'\b[^\n]*:=\s*([^\n]+)', lean)
        assert found is not None, name
        return ast.literal_eval(found.group(1).replace('![', '['))

    vertex_index = {v: i for i, v in enumerate(retained)}
    edge_index = {native.edge(*e): i for i, e in enumerate(edges)}
    edge_index.update({native.edge(a, v): len(edges) + p
                       for p, (a, v) in enumerate(ports)})
    assert literal('inc') == [set(vertex_index[v] for v in e) for e in edges] + [
        {vertex_index[v]} for a, v in ports]
    assert literal('ends') == [(vertex_index[u], vertex_index[v]) for u, v in edges]
    assert literal('star') == [[edge_index[native.edge(v, w)] for w in rotation[v]]
                               for v in retained]
    assert literal('shoreEdges') == shore
    assert literal('representative') == [[c - 1 for c in s] for s in representatives]
    for t, s in enumerate(representatives):
        for i, pair in enumerate(native.PAIRS):
            channels = literal('channels')[t][i]
            assert {tuple(sorted(c)) for c in channels if c} == set(
                native.current_components(s, edges, ports, pair))
            for channel in channels:
                assert all(any(a in row and b in row for row in incidence.values())
                           for a, b in zip(channel, channel[1:]))
    invariant = {tuple(p[c - 1] for c in s)
                 for s in representatives for p in permutations((1, 2, 3))}
    assert len(representatives) == 3 and len(invariant) == 18
    small, accepted = native.words()
    initial = representatives[0]
    assert initial[-6:] in small

    def proper(s):
        return all({s[e] for e in row} == {1, 2, 3} for row in incidence.values())

    def score(s):
        defects = set(native.defects(s, rotation, path, ports, edges))
        return len(defects), len(defects & shore)

    def key(s):
        return score(s)[0]

    assert all(proper(s) and score(s)[0] == 23 and s[-6:] not in accepted
               for s in invariant)
    phases = admitted = 0
    adjacency = {}
    for s in sorted(invariant):
        neighbors = set()
        for pair in native.PAIRS:
            parts = native.current_components(s, edges, ports, pair)
            for bits in range(1 << len(parts)):
                chosen = tuple(e for j, part in enumerate(parts)
                               if bits >> j & 1 for e in part)
                following = native.switched(s, pair, chosen)
                assert proper(following)
                phases += 1
                if key(following) <= key(s):
                    assert following in invariant
                    neighbors.add(following)
                    admitted += 1
        adjacency[s] = neighbors
    reached, queue = {initial}, deque([initial])
    while queue:
        current = queue.popleft()
        for following in adjacency[current]:
            if following not in reached:
                reached.add(following)
                queue.append(following)
    assert reached == invariant

    current = initial
    scores, words = [score(current)], [current[-6:]]
    for command in fixture['unrestricted_repair']:
        pair = tuple(command['pair'])
        part = tuple(command['component_edge_indices'])
        assert part in native.current_components(current, edges, ports, pair)
        current = native.switched(current, pair, part)
        assert proper(current)
        scores.append(score(current))
        words.append(current[-6:])
    assert current[-6:] in accepted and scores == [(23, 6), (26, 6), (28, 8)]
    native.check_patch_colourings(initial, current, rotation, larger, path,
                                 ports, edges, vertices, layout)
    return {
        'classification': 'FINITE_INVARIANT_TOTAL_DEFECT_MONOTONE_L0_OBSTRUCTION',
        'scope': 'Nonincreasing total defects cannot repair every supplied smaller-map field, even with arbitrary current component-union phases.',
        'endpoint_geometry': geometry, 'exterior_vertices': len(retained),
        'internal_edges': len(edges), 'ordered_ports': len(ports),
        'explicit_representatives': 3, 'invariant_fields': len(invariant),
        'invariant_total_defects': 23,
        'invariant_shore_defect_distribution': dict(Counter(score(s)[1] for s in invariant)),
        'current_union_phases_checked': phases,
        'non_increasing_total_phases': admitted, 'monotone_reachable_fields': len(reached),
        'rim_admitting_invariant_fields': 0,
        'unrestricted_repair_steps': len(fixture['unrestricted_repair']),
        'unrestricted_repair_scores': scores, 'unrestricted_repair_words': words,
        'literal_smaller_and_larger_colourings_checked': True,
        'complete_colouring_enumeration_used': False,
        'literal_Lean_incidence_and_chain_data_match_source': True,
        'global_L0_refuted': False, 'kernel_result_claimed_by_replay': False,
        'catalogue_entries_removed': 0,
        'sha256': {str(p.relative_to(REPO)): hashlib.sha256(p.read_bytes()).hexdigest()
                   for p in (source_path, lean_path, HERE / 'l0-monotone-trap-input.json',
                             Path(__file__).resolve(), HERE / 'check_l0_defect_selector.py')},
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    result = json.loads(json.dumps(replay(json.loads(
        (HERE / 'l0-monotone-trap-input.json').read_text()))))
    if args.check:
        assert result == json.loads((HERE / 'l0-monotone-trap-replay.json').read_text())
        print('Monotone invariant, all current phases and unrestricted literal repair passed.')
    else:
        print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
