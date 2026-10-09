#!/usr/bin/env python3
"""Replay the loss of repair-update information in a joint boundary summary.

Two reachable proper retained colourings have the same boundary word and all
three bichromatic endpoint matchings. An identical port-labelled switch then
produces different endpoint matchings. The source and smaller-map input are
reused from the existing literal stopped-row fixture. No universal repair or
impossibility theorem is inferred from this finite program check.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

from alternating_lobe_probe import data
from stopped_row_repair_probe import (
    edge, open_state, proper, reconstruct, small_map, validate_open,
)

HERE = Path(__file__).resolve().parent
PAIRS = ((1, 2), (1, 3), (2, 3))


def components(state, pair):
    """Compute whole components independently with a disjoint-set forest."""
    kept, legs = state
    parent = {}

    def root(v):
        parent.setdefault(v, v)
        while parent[v] != v:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v

    def join(u, v):
        ru, rv = root(u), root(v)
        if ru != rv:
            parent[rv] = ru

    for (u, v), c in kept.items():
        if c in pair:
            join(u, v)
    for i, (v, c) in legs.items():
        if c in pair:
            join(v, ('port', i))
    groups = {}
    for e, c in kept.items():
        if c in pair:
            groups.setdefault(root(e[0]), dict(edges=[], ports=[]))['edges'].append(e)
    for i, (v, c) in legs.items():
        if c in pair:
            groups.setdefault(root(v), dict(edges=[], ports=[]))['ports'].append(i)
    answer = []
    for group in groups.values():
        group['edges'].sort()
        group['ports'].sort()
        assert len(group['ports']) in (0, 2)
        answer.append(dict(pair=list(pair), **group))
    return answer


def word(state):
    return tuple(state[1][i][1] for i in sorted(state[1]))


def observation(state):
    return (word(state), tuple(tuple(sorted(tuple(c['ports'])
             for c in components(state, pair) if c['ports'])) for pair in PAIRS))


def move(graph, row, state, command):
    candidates = [c for c in components(state, tuple(command['pair']))
                  if c['ports'] == command['ports']]
    if 'edges' in command:
        expected = [tuple(e) for e in command['edges']]
        candidates = [c for c in candidates if c['edges'] == sorted(expected)]
    assert len(candidates) == 1, 'The command must identify one actual component'
    component = candidates[0]
    kept, legs = dict(state[0]), dict(state[1])
    swap = component['pair'][0] ^ component['pair'][1]
    for e in component['edges']:
        kept[e] ^= swap
    for i in component['ports']:
        owner, colour = legs[i]
        legs[i] = owner, colour ^ swap
    after = kept, legs
    validate_open(graph, row, after)
    return after, component


def immediate_words(state):
    answers = set()
    for pair in PAIRS:
        for component in components(state, pair):
            out = list(word(state))
            for port in component['ports']:
                out[port] ^= pair[0] ^ pair[1]
            answers.add(tuple(out))
    return answers


def digest(state):
    return hashlib.sha256(repr((sorted(state[0].items()),
                               sorted(state[1].items()))).encode()).hexdigest()


def replay(inputs):
    specification = json.loads(inputs.read_text())
    cases = json.loads((HERE/'stopped-row-command-inputs.json').read_text())['cases']
    case = next(c for c in cases if c['id'] == specification['case'])
    assert case['source_rotation_sha256'] == specification['source_rotation_sha256']
    assert hashlib.sha256(case['source_rotation'].encode()).hexdigest() == case['source_rotation_sha256']
    graph, _, rho, _ = data(case['source_rotation'])
    row = case['row']
    small, left, right, _, geometry = small_map(graph, rho, row, case['shift'])
    assert geometry['simple_cubic'] and geometry['connected']
    assert not geometry['bridges'] and geometry['euler'] == 2
    colouring = {edge(u, v): c for u, v, c in case['smaller_colouring']}
    assert proper(small, colouring)
    first = open_state(graph, row, colouring, left, right, case['shift'])
    validate_open(graph, row, first)
    for command in specification['prefix']:
        first, _ = move(graph, row, first, command)
    second, hidden = move(graph, row, first, specification['invisible_cycle'])
    assert hidden['ports'] == [] and first[0] != second[0]
    assert observation(first) == observation(second)
    assert reconstruct(graph, row, first) is None
    assert reconstruct(graph, row, second) is None
    assert immediate_words(first) == immediate_words(second)
    after_first, path1 = move(graph, row, first, specification['visible_path'])
    after_second, path2 = move(graph, row, second, specification['visible_path'])
    assert path1['edges'] == path2['edges']
    assert word(after_first) == word(after_second)
    assert observation(after_first) != observation(after_second)
    differences = []
    for i, pair in enumerate(PAIRS):
        a = observation(after_first)[1][i]
        b = observation(after_second)[1][i]
        for ports in sorted(set(a)-set(b)):
            differences.append(dict(pair=list(pair), ports=list(ports)))
    assert differences
    witness = differences[0]
    final, _ = move(graph, row, after_first, witness)
    second_candidates = [c for c in components(after_second, tuple(witness['pair']))
                         if c['ports'] == witness['ports']]
    assert not second_candidates
    return dict(classification='EXACT_FINITE_JOINT_OBSERVER_COUNTEREXAMPLE',
                source_rotation_sha256=case['source_rotation_sha256'],
                source_vertices=len(graph), smaller_vertices=len(small),
                prefix_components=len(specification['prefix']),
                hidden_cycle_edges=len(hidden['edges']),
                shared_word_and_all_three_matchings=True,
                shared_immediate_boundary_effect_set=True,
                shared_visible_path=specification['visible_path'],
                path_supports_equal=path1['edges'] == path2['edges'],
                different_post_path_matchings=True,
                distinguishing_next_path=witness,
                initial_state_sha256=digest(first), hidden_state_sha256=digest(second),
                next_boundary_word=list(word(final)),
                scope='A boundary word and all three endpoint matchings do not determine labelled repair updates. This is an independent finite program replay, not a Lean theorem, a universal repair obstruction or a catalogue reduction.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--inputs', type=Path, default=HERE/'joint-web-observer-inputs.json')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    result = replay(args.inputs)
    if args.output:
        args.output.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(result, indent=2))
