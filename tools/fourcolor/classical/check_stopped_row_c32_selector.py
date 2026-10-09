#!/usr/bin/env python3
"""Independently replay the compact selector on actual retained components.

The Lean input classification and universal reconstruction are separate kernel
proofs. This program checks the selector data against graph components, proper
stars, original edge identities and the full ring reconstruction.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
from pathlib import Path

import stopped_row_repair_probe as repair
from alternating_lobe_probe import data
from generate_dual_truncate_certificates import decoded_table

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
LEAN = REPO / 'lean/mettapedia/Mettapedia/GraphTheory/FourColor'


def byte_word(text, name):
    marker = f'def {name} : ByteArray := ByteArray.mk #['
    payload = text.split(marker, 1)[1].split(']', 1)[0]
    return [int(x) for x in re.findall(r'\d+', payload)]


def replay():
    inputs = HERE / 'stopped-row-command-inputs.json'
    classification_path = LEAN / 'StoppedRowC32Classification.lean'
    selector_path = LEAN / 'StoppedRowC32Selector.lean'
    source_path = LEAN / 'StoppedRowChordedRepair.lean'
    case = json.loads(inputs.read_text())['cases'][0]
    assert case['id'] == 'ChordedC32' and case['shift'] == 1
    graph, _, rho, _ = data(case['source_rotation'])
    raw = [[int(x) for x in part.split(',')]
           for part in case['source_rotation'].split(';')]
    row = case['row']
    cut = set(row)
    small, left, right, _, geometry = repair.small_map(graph, rho, row, 1)
    assert geometry['simple_cubic'] and geometry['connected']
    assert not geometry['bridges'] and geometry['euler'] == 2
    source_edges = sorted(repair.edge(*e) for e in graph.edges())
    small_edges = sorted(repair.edge(*e) for e in small.edges())
    source = source_path.read_text()
    edge_map = decoded_table(source, 'edgeMap')
    reps = decoded_table(source, 'sourceRepresentatives')
    canonical = byte_word(classification_path.read_text(), 'canonicalData')
    selector = selector_path.read_text()
    masks = byte_word(selector, 'maskData')
    seeds = byte_word(selector, 'seedData')
    ring_indices = byte_word(selector, 'ringIndexData')
    assert (len(canonical), len(masks), len(seeds), len(ring_indices)) == (300, 120, 10, 48)
    pairs = [(1, 2), (1, 3), (1, 2)]
    cases = []
    for j in range(10):
        word = canonical[30*j:30*(j+1)]
        assert repair.proper(small, dict(zip(small_edges, word)))
        state = repair.open_state(graph, row, dict(zip(small_edges, word)), left, right, 1)
        before = [word[e] for e in edge_map]
        component_counts = []
        for t, pair in enumerate(pairs):
            flags = [(masks[12*j + 4*t + v//8] >> (v % 8)) & 1 for v in range(32)]
            assert all(not flags[v] for v in cut)
            kept, ports = dict(state[0]), dict(state[1])
            selected_count = 0
            for end, action in repair.actions(state):
                if tuple(action['pair']) != pair:
                    continue
                edges = [e for e in state[0] if state[0][e] != end[0][e]]
                owners = {v for e in edges for v in e} | {
                    state[1][i][0] for i in action['ports']}
                assert owners and len({flags[v] for v in owners}) == 1
                if not flags[next(iter(owners))]:
                    continue
                selected_count += 1
                for e in edges:
                    kept[e] ^= pair[0] ^ pair[1]
                for i in action['ports']:
                    v, c = ports[i]
                    ports[i] = (v, c ^ pair[0] ^ pair[1])
            # Independently compare component switches with the declared command.
            commanded = []
            for e, rep in enumerate(reps):
                v, slot = divmod(rep, 3)
                owner = v if v not in cut else raw[v][slot]
                c = before[e]
                commanded.append(c ^ pair[0] ^ pair[1]
                                 if flags[owner] and c in pair else c)
            for v in set(graph) - cut:
                for w in graph[v]:
                    e = repair.edge(v, w)
                    expected = kept[e] if w not in cut else ports[row.index(w)][1]
                    assert commanded[source_edges.index(e)] == expected
            state = kept, ports
            repair.validate_open(graph, row, state)
            before = commanded
            component_counts.append(selected_count)
        word = [state[1][i][1] for i in range(12)]
        partial = [0]
        for c in word:
            partial.append(partial[-1] ^ c)
        reconstructed = [seeds[j] ^ partial[i+1] if i < 12 else before[e]
                         for e, i in enumerate(ring_indices)]
        assert repair.proper(graph, dict(zip(source_edges, reconstructed)))
        for e, i in enumerate(ring_indices):
            if i < 12:
                assert source_edges[e] == repair.edge(row[i], row[(i+1) % 12])
            else:
                assert reconstructed[e] == before[e]
        cases.append({'input': j, 'stages': 3, 'selected_components': component_counts})
    programs = [Path(__file__), HERE / 'stopped_row_repair_probe.py',
                HERE / 'alternating_lobe_probe.py',
                HERE / 'generate_dual_truncate_certificates.py']
    artifacts = [inputs, classification_path, selector_path, source_path] + programs
    return {
        'scope': 'Independent exact component replay; kernel theorems establish universal input coverage and reconstruction.',
        'canonical_inputs': 10,
        'stages_per_input': 3,
        'canonical_payload_bytes': len(canonical),
        'selector_payload_bytes': len(masks) + len(seeds) + len(ring_indices),
        'closed_and_open_components_included': True,
        'components_recomputed_each_stage': True,
        'cases': cases,
        'sha256': {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in artifacts},
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit('Run without Python optimization: assertions are replay checks.')
    report = replay()
    text = json.dumps(report, indent=2) + '\n'
    if args.output:
        protected = {p.resolve() for p in [Path(__file__), HERE / 'stopped-row-command-inputs.json']}
        if args.output.resolve() in protected or args.output.resolve().is_relative_to(LEAN.resolve()):
            parser.error('Output must not overwrite proof sources or replay inputs.')
        args.output.write_text(text)
    else:
        print(text, end='')


if __name__ == '__main__':
    main()
