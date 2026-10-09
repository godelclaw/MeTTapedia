#!/usr/bin/env python3
"""Replay the literal cap-interior exchange and its native stopping witness.

The existing common command history is checked first. The exchange changes
complete cyclic stars, preserves all original ring ports, and carries the
same joint field. This finite replay is separate from the Lean universal
reconstruction and unbounded-height theorems. No colouring search is run.
"""
from __future__ import annotations

import argparse
from collections import Counter
import copy
import hashlib
import json
from pathlib import Path
import re

import networkx as nx

from check_joint_stopping_seam import literal_stop, short_returns, source_caps
from check_residual_joint_repair import numbers, replay as replay_history
from check_stopped_residual_corridor import class_check
from check_stopped_row_c32_selector import byte_word

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[2] / 'lean/mettapedia/Mettapedia/GraphTheory/FourColor'


def refinement_hash(graph):
    """A label-independent degree/neighbour refinement invariant."""
    colours = {v: str(graph.degree(v)) for v in graph}
    for _ in range(12):
        colours = {v: hashlib.sha256(json.dumps(
            [colours[v], sorted(colours[w] for w in graph[v])]).encode()).hexdigest()
                   for v in graph}
    return hashlib.sha256(json.dumps(sorted(colours.values())).encode()).hexdigest()


def replay():
    replay_history()
    inputs = HERE / 'stopped-row-command-inputs.json'
    case = next(c for c in json.loads(inputs.read_text())['cases'] if c['id'] == 'Residual228')
    raw, removed, ports = source_caps(case)
    retained = set(raw) - removed
    assert raw[9] == [7, 110, 10] and raw[10] == [9, 205, 11]
    edges = sorted({tuple(sorted((v, w))) for v in raw for w in raw[v]})
    original = LEAN / 'StoppedRowResidualRepair.lean'
    commands = LEAN / 'StoppedResidualJointRepair.lean'
    colours = list(byte_word(original.read_text(), 'reconstructedWord'))
    text = commands.read_text()
    for j in range(1, 8):
        update = re.search(r'def f' + str(j) + r' : Fin 342 → Color := command f(\d+) (\.\w+)', text)
        assert update is not None and int(update.group(1)) == j-1
        pair = (1, 2) if update.group(2) == '.redBlue' else (1, 3)
        for e in numbers(text, f'edges{j}'):
            if colours[e] in pair:
                colours[e] = sum(pair)-colours[e]
    field = dict(zip(edges, colours))
    assert len(field) == len(colours) == 342
    assert field[9, 110] == field[10, 11]

    changed = copy.deepcopy(raw)
    changed[9], changed[10] = [7, 10, 11], [9, 110, 205]
    changed[110] = [10 if v == 9 else v for v in raw[110]]
    changed[11] = [9 if v == 10 else v for v in raw[11]]
    for old, new in (((9, 110), (10, 110)), ((10, 11), (9, 11))):
        assert new not in field
        field[new] = field.pop(old)
    _, faces, _ = class_check(changed)
    assert all({field[tuple(sorted((v, w)))] for w in changed[v]} == {1, 2, 3}
               for v in retained)
    new_case = copy.deepcopy(case)
    new_case['source_rotation'] = ';'.join(','.join(map(str, changed[v])) for v in sorted(changed))
    new_case['source_rotation_sha256'] = hashlib.sha256(new_case['source_rotation'].encode()).hexdigest()
    _, new_removed, new_ports = source_caps(new_case)
    assert new_removed == removed and new_ports == ports
    assert short_returns(new_case) == short_returns(case)
    source, terminal, stop = literal_stop(new_case)
    width = len(ports)//2
    labels = {v: i for i, v in enumerate(sorted(retained))}
    terminal_field = {tuple(sorted(labels[v] for v in e)): c
                      for e, c in field.items() if all(v in retained for v in e)}
    for i in range(width):
        left, right = ports[2*i][0], ports[2*((i-1) % width)+1][0]
        a = field[tuple(sorted(ports[2*i]))]
        b = field[tuple(sorted(ports[2*((i-1) % width)+1]))]
        assert a == b
        terminal_field[tuple(sorted((labels[left], labels[right])))] = a
    assert all({terminal_field[tuple(sorted((v, w)))] for w in terminal[v]} == {1, 2, 3}
               for v in terminal)
    old_graph = nx.Graph((v, w) for v in raw for w in raw[v] if v in retained and w in retained)
    new_graph = nx.Graph((v, w) for v in changed for w in changed[v] if v in retained and w in retained)
    old_hash, new_hash = refinement_hash(old_graph), refinement_hash(new_graph)
    files = (inputs, original, commands, Path(__file__))
    return {'scope': 'Finite original-source replay; universal reconstruction and unbounded-height coverage are separate Lean results.',
            'exchanged_vertices': [9, 10],
            'removed_internal_attachments': [[9, 110], [10, 11]],
            'new_internal_attachments': [[10, 110], [9, 11]],
            'central_edge_retained': [9, 10],
            'complete_stars_replaced_in_cyclic_order': True,
            'source_vertices': len(changed),
            'source_face_lengths': dict(Counter(map(len, faces))),
            'source_rotation_sha256': new_case['source_rotation_sha256'],
            'ordered_ring_ports_retained': len(ports),
            'short_returns': short_returns(new_case),
            'exchanged_leg_colours_equal': True,
            'all_retained_stars_proper': True,
            'joint_seam_equalities': width,
            'literal_terminal_tait': True,
            'stopping': stop,
            'cap_graph_hashes': [old_hash, new_hash],
            'cap_graphs_certifiably_nonisomorphic_by_different_hashes': old_hash != new_hash,
            'new_stored_colour_values': 0,
            'new_colouring_searches': 0,
            'sha256': {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in files}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit('Replay assertions require Python without optimization.')
    result = json.loads(json.dumps(replay()))
    if args.check:
        assert result == json.loads((HERE / 'residual-interior-exchange-replay.json').read_text())
        print('Residual interior exchange: changed cyclic stars, original ports, joint field and native stop passed.')
    elif args.output:
        if args.output.suffix != '.json' or args.output.resolve() == (HERE / 'stopped-row-command-inputs.json').resolve():
            parser.error('Output must be a separate JSON receipt.')
        args.output.write_text(json.dumps(result, indent=2)+'\n')
    else:
        print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
