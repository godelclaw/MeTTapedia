#!/usr/bin/env python3
"""Check a branched construction without any of the three diamond masks.

B_(1,1) is the construction of Brinkmann, Goedgebeur and McKay,
arXiv:1207.7010v2, Figures 1 and 2. The construction lineage and one
physical repair are independent program checks. The constructor bridge,
kernel replay of this control and a universal colouring repair law remain
separate obligations.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path

import networkx as nx

from check_branched_constructor_repair import (
    C, class_check, data, edge, extension, insert, occurrences, proper,
    rotation_hash,
)
from diamond_supply_probe import control

HERE = Path(__file__).resolve().parent
INPUT = HERE/'branched-diamond-supply-input.json'
RECEIPT = HERE/'branched-diamond-supply-replay.json'

if not __debug__:
    raise SystemExit('Run without Python optimization: assertions are audit checks.')


def inspect(rotation):
    graph, faces, labels = class_check(rotation)
    length = lambda d: len(faces[labels[d]])
    rho = lambda d: (d[0], rotation[d[0]][(rotation[d[0]].index(d[1])+1) % 3])
    flanked = [d for d in labels
               if length(rho(rho(d))) == length(rho(rho(d[::-1]))) == 5]
    counts = Counter()
    neighbours = []
    for face in faces:
        n = len(face)
        word = [length(d[::-1]) for d in face]
        neighbours.append(word.count(5))
        for k in range(n):
            if n == 5 and all(word[(k+j) % n] == 5 for j in (1, 2, 3)):
                counts['six_port'] += 1
            if [word[(k+j) % n] for j in (0, 1, -1)] == [6, 5, 5]:
                counts['seven_port' if n == 5 else 'eight_port'] += 1
    assert bool(counts) == bool(flanked)
    return dict(vertices=len(graph), edges=graph.number_of_edges(), faces=len(faces),
                face_lengths=dict(sorted(Counter(map(len, faces)).items())),
                maximum_pentagonal_neighbours=max(neighbours),
                flanked_darts=len(flanked), diamond_masks=dict(counts),
                rotation_sha256=rotation_hash(rotation))


def replay():
    raw = json.loads(INPUT.read_text())
    parent = {v: list(map(int, row.split(',')))
              for v, row in enumerate(raw['source_rotation'].split(';'))}
    assert raw['source_rotation'] == control(3)['rotation']
    sites = occurrences(parent, set(), *raw['parameters'])
    path, ports, layout = next(s for s in sites if list(s[0]) == raw['path'])
    assert [list(p) for p in ports] == raw['ordered_ports']
    child, vertices = insert(parent, path, ports, layout)
    parent_info, child_info = inspect(parent), inspect(child)
    assert not child_info['flanked_darts'] and not child_info['diamond_masks']
    children = []
    for p, ps, shape in sites:
        construction, _ = insert(parent, p, ps, shape)
        children.append(inspect(construction))

    all_edges = sorted({edge(v, w) for v in parent for w in parent[v]})
    field = dict(zip(all_edges, map(int, raw['source_colour_word'])))
    assert len(raw['source_colour_word']) == len(all_edges)
    assert proper(parent, field)
    retained, edges, incidence, _ = data(parent, path, ports)
    actual = [field[e] for e in edges] + [field[edge(v, w)] for v, w in ports]
    initial_word = actual[-len(ports):]
    assert extension(tuple(initial_word), tuple(layout[1]),
                     tuple(sorted(layout[2].items())), layout[0]) is None
    histories = []
    for command in raw['actual_component_history']:
        pair, selected = tuple(command['pair']), set(command['component_vertices'])
        active = nx.Graph()
        active.add_nodes_from(retained)
        active.add_edges_from(e for e, c in zip(edges, actual) if c in pair)
        assert selected in list(nx.connected_components(active))
        for k, e in enumerate(edges):
            if set(e) <= selected and actual[k] in pair:
                actual[k] = sum(pair)-actual[k]
        touched = []
        for k, (_, v) in enumerate(ports):
            if v in selected and actual[len(edges)+k] in pair:
                actual[len(edges)+k] = sum(pair)-actual[len(edges)+k]
                touched.append(k)
        assert all({actual[k] for k in triple} == C for triple in incidence.values())
        histories.append(dict(pair=pair, component_vertices=sorted(selected),
                              ordered_ports_changed=touched))
    witness = extension(tuple(actual[-len(ports):]), tuple(layout[1]),
                        tuple(sorted(layout[2].items())), layout[0])
    assert witness is not None
    cycle, chords = witness
    target = dict(zip(edges, actual))
    for k, (_, w) in enumerate(ports):
        target[edge(vertices[layout[1][k]], w)] = actual[len(edges)+k]
    for k, v in enumerate(vertices):
        target[edge(v, vertices[(k+1) % layout[0]])] = cycle[k]
    for k, c in chords.items():
        target[edge(vertices[k], vertices[layout[2][k]])] = c
    assert proper(child, target)
    return dict(
        classification='PROGRAM_COUNTEREXAMPLE_TO_DIAMOND_SUPPLY_FROM_B11',
        source=parent_info, constructed=child_info,
        parameters=raw['parameters'], old_path=path, ordered_ports=ports,
        constructed_interior_vertices=layout[0],
        constructed_chords=sum(k < v for k, v in layout[2].items()),
        all_admissible_sites=len(sites),
        sites_without_diamond=sum(not c['diamond_masks'] for c in children),
        checked_smaller_colourings=1, initial_word=initial_word,
        repaired_word=actual[-len(ports):], actual_component_history=histories,
        target_colour_sha256=hashlib.sha256(json.dumps(sorted(target.items())).encode()).hexdigest(),
        all_original_chords_retained=True, every_target_vertex_proper=True,
        kernel_geometry_replay='Cost probe stopped; this receipt is program evidence.',
        retained_obligations=[
            'Prove exact constructor lineage and recognition in Lean.',
            'Prove a universal compatible repair law with a terminating physical history.',
            'Supply continuing strict induction on an unbounded internally varying domain.',
        ], catalogue_entries_removed=0), child


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    result, _ = replay()
    result = json.loads(json.dumps(result))
    if args.check:
        assert result == json.loads(RECEIPT.read_text())
    else:
        RECEIPT.write_text(json.dumps(result, indent=2)+'\n')
    print('B(1,1): %s -> %s vertices; %s/%s sites lack a diamond; one input repairs in %s switch(es).'
          % (result['source']['vertices'], result['constructed']['vertices'],
             result['sites_without_diamond'], result['all_admissible_sites'],
             len(result['actual_component_history'])))


if __name__ == '__main__':
    main()
