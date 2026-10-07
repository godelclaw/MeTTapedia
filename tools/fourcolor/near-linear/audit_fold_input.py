#!/usr/bin/env python3
"""Replay the literal path fold and two adaptive reconstruction witnesses.

The generic quotient/readback laws are Lean theorems. This independent
program verifies the displayed sphere, complete quotient adjacency, joint
inputs, connected-pair obstructions and fresh physical histories. It does
not export a strategy table or claim uniform geometric supply.
"""

import argparse
import ast
from hashlib import sha256
import json
from pathlib import Path
import re
import time

from audit_actual_fibre_supply import rows
from audit_boundary_observation import components, proper
from audit_diamond_sources import require
from audit_five_triangle_collapse import graph


SOURCE_PIN = '932265e50ca2493734dc03f20b4259d6506e968b6cbd8bc16b48f9f53083ae82'
AMBIENT_PIN = 'deeef60beff868e270b4db6dacc8d43f03d5925a56fc019ff50a87290464c1eb'
LEAN = 'lean/fourcolor-classical/MettapediaFourColor/'


def flat(raw, name):
    match = re.search(rf'^def {name}\b[^\n]* := (!?\[[^\n]+\])$', raw, re.M)
    require(match is not None, f'Missing literal {name}')
    return ast.literal_eval(match[1].replace('![', '['))


def cases(raw, name):
    match = re.search(rf'^def {name}\b', raw, re.M)
    require(match is not None, f'Missing cases {name}')
    suffix = raw[match.end():]
    end = re.search(r'^(?:def|theorem|noncomputable def)\b', suffix, re.M)
    if end is not None:
        suffix = suffix[:end.start()]
    found = re.findall(r'^\s*\| ([01]) => ([^\n]+)$', suffix, re.M)
    require([int(i) for i, _ in found] == [0, 1], f'Incomplete cases {name}')
    return [ast.literal_eval(re.sub(r'\bc([0-3])\b', r'\1', value).replace('![', '['))
            for _, value in found]


def verify(here):
    start = time.monotonic()
    root = here.parents[2]
    source = (here/'D0099.conf').read_bytes()
    ambient_raw = (root/LEAN/'StripHighPortExample.lean').read_bytes()
    require(sha256(source).hexdigest() == SOURCE_PIN, 'Source pin changed')
    require(sha256(ambient_raw).hexdigest() == AMBIENT_PIN, 'Ambient pin changed')
    ambient = {v: set(ns) for v, ns in enumerate(rows(ambient_raw.decode(), 'star'))}
    smaller_raw = (root/LEAN/'StripFoldExample.lean').read_text()
    repair_raw = (root/LEAN/'StripFoldRepairExample.lean').read_text()
    fold = flat(smaller_raw, 'fold')
    preimages = flat(smaller_raw, 'preimages')
    rotation = flat(smaller_raw, 'star')
    smaller = {v: set(row) for v, row in enumerate(rotation)}
    require(len(smaller) == 37 and len(ambient) == 39, 'Wrong reduction sizes')
    require(all(preimages[u] == [v for v in range(39) if fold[v] == u]
                for u in range(37)), 'Wrong quotient fibres')
    expected = {u: {fold[y] for x in preimages[u] for y in ambient[x] if fold[y] != u}
                for u in range(37)}
    require(smaller == expected, 'Incomplete quotient adjacency')
    require(all(v not in ns and all(v in smaller[w] for w in ns)
                for v, ns in smaller.items()), 'Not a simple undirected quotient')
    require(all(len(row) == len(set(row)) for row in rotation), 'Repeated rotation entry')
    darts = {(u, v) for u, ns in smaller.items() for v in ns}
    unseen = darts.copy()
    faces = []
    while unseen:
        first = min(unseen)
        dart = first
        cycle = []
        while dart not in cycle:
            cycle.append(dart)
            u, v = dart
            dart = (v, rotation[v][(rotation[v].index(u)+1) % len(rotation[v])])
        require(dart == first and len(cycle) == 3, 'Nontriangular quotient face')
        require(set(cycle) <= unseen, 'Repeated quotient face')
        unseen.difference_update(cycle)
        faces.append(cycle)
    tour = flat(smaller_raw, 'tour')
    require(set(tour) == set(range(37)) and all(v in smaller[u] for u, v in zip(tour, tour[1:])),
            'Quotient is not connected by the displayed walk')
    require(37-len(darts)//2+len(faces) == 2, 'Quotient Euler balance failed')
    ring, decoded = graph(source)
    point = lambda v: v if v < ring else v+20
    require(all(ambient[point(v)] == {point(w) for w in decoded[v]}
                for v in range(ring, len(decoded))), 'A source core star changed')

    include = flat(repair_raw, 'includeVertex')
    require(include == [v for v in range(39) if v != 32], 'Wrong induced partial map')
    index = {v: i for i, v in enumerate(include)}
    partial = {i: {index[w] for w in ambient[v] if w != 32} for i, v in enumerate(include)}
    observed = {index[v] for v in ambient[32]}
    quotient_values = cases(repair_raw, 'quotientValues')
    values = cases(repair_raw, 'values')
    pairs = cases(repair_raw, 'switchPair')
    chains = cases(repair_raw, 'switchChain')
    block_chains = cases(repair_raw, 'blockChain')
    block_starts = cases(repair_raw, 'blockStart')
    block_ends = cases(repair_raw, 'blockEnd')
    palette_pairs = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    histories = []
    for s in range(2):
        proper(smaller, dict(enumerate(quotient_values[s])))
        require([quotient_values[s][fold[v]] for v in include] == values[s][0],
                'Initial witness is not the quotient readback')
        for colour in values[s]:
            proper(partial, dict(enumerate(colour)))
        for t in range(2):
            colour = values[s][t]
            require({colour[v] for v in observed} == set(range(4)), 'Palette is not represented')
            for k, (a, b) in enumerate(palette_pairs):
                chain = block_chains[s][t][k]
                u, v = block_starts[s][t][k], block_ends[s][t][k]
                require(u in observed and v in observed and u in chain and v in chain,
                        'Unobserved pair representative')
                require(colour[u] == a and colour[v] == b, 'Wrong pair representatives')
                require(all(colour[x] in {a, b} for x in chain), 'Inactive blocking chain')
                require(all(y in partial[x] for x, y in zip(chain, chain[1:])),
                        'Disconnected blocking chain')
        history = []
        for t in range(3):
            a, b = pairs[s][t]
            support = set(chains[s][t])
            require(all(y in partial[x] for x, y in zip(chains[s][t], chains[s][t][1:])),
                    'Disconnected switch support')
            actual = components(partial, dict(enumerate(values[s][t])), (a, b))
            require(support in [set(c) for c in actual], 'Support is not a fresh actual component')
            target = [c^(a^b) if v in support else c for v, c in enumerate(values[s][t])]
            require(target == values[s][t+1], 'Switch does not reach the recorded target')
            history.append({'pair': [a, b], 'ambient_support': sorted(include[v] for v in support)})
        spare = [1, 2][s]
        require(all(values[s][3][v] != spare for v in observed), 'No spare colour at the endpoint')
        whole = [spare if v == 32 else values[s][3][index[v]] for v in range(39)]
        proper(ambient, dict(enumerate(whole)))
        histories.append(history)
    require(all(values[0][1][v] == values[0][2][v] for v in observed), 'Middle move is not silent at the hole')
    for t in [1, 2]:
        colour = [values[0][t][index[preimages[u][0]]] for u in range(37)]
        proper(smaller, dict(enumerate(colour)))
        require([colour[fold[v]] for v in include] == values[0][t], 'Prepared quotient roundtrip failed')
    return {
        'classification': 'Independent deterministic replay of two literal induction inputs; generic laws and policy obstructions are separate Lean proofs',
        'pins': {LEAN+'StripHighPortExample.lean': AMBIENT_PIN, 'D0099.conf': SOURCE_PIN},
        'ambient_vertices': 39, 'quotient_vertices': 37, 'partial_vertices': 38,
        'quotient_darts': len(darts), 'quotient_faces': len(faces),
        'checked_induction_inputs': 2, 'connected_pair_obstruction_paths': 24,
        'physical_histories': histories,
        'same_hole_observation_different_next_repair': True,
        'prepared_states_are_quotient_readbacks': True,
        'new_strategy_certificate_bytes': 0,
        'catalogue_entries_removed': 0, 'original_certificate_dependencies_removed': 0,
        'seconds': time.monotonic()-start,
        'scope': 'Generic graph-map readback, exact shared-end contract and strict decrease do not establish ambient planarity in general, uniform useful repair, a three-switch bound or independent occurrence supply.'
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    result = verify(Path(__file__).resolve().parent)
    output = json.dumps(result, indent=2)+'\n'
    if args.output is not None:
        args.output.write_text(output)
    print(output, end='')


if __name__ == '__main__':
    main()
