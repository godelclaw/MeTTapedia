#!/usr/bin/env python3
"""Replay actual two-row stopping, short returns and native seam choices.

The finite observations are independent checks of the decoded controls.
Universal reconstruction and literal retained stars are proved separately
in Lean. No colouring search or new colour word is emitted.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
from itertools import permutations
import json
from pathlib import Path

import networkx as nx

from check_annular_layer_reduction import exposed_cap, decompose
from check_stopped_residual_corridor import sewing, class_check
from check_stopped_row_c32_selector import byte_word

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[2] / 'lean/mettapedia/Mettapedia/GraphTheory/FourColor'


def source_caps(case):
    raw = {i: list(map(int, word.split(',')))
           for i, word in enumerate(case['source_rotation'].split(';'))}
    deleted = set(case['row'])
    ports = [(next(w for w in raw[v] if w not in deleted), v)
             for v in case['row']]
    return raw, deleted, ports


def short_returns(case):
    raw, deleted, ports = source_caps(case)
    width = len(ports) // 2

    def rho(d):
        v, w = d
        return v, raw[v][(raw[v].index(w) + 1) % 3]

    def phi(d):
        return rho(d[::-1])

    lengths = []
    for j, port in enumerate(ports):
        i, side = divmod(j, 2)
        target = ports[2 * ((i + (1 if side else -1)) % width) + side]
        first = rho(port)
        assert all(v not in deleted for v in first)
        end = phi(first)
        if end == target:
            lengths.append(2)
        else:
            assert all(v not in deleted for v in end)
            assert phi(end) == target
            lengths.append(3)
    return dict(Counter(lengths))


def literal_stop(case):
    rotation, count, width = sewing(case, 2, 0)
    source_graph, faces, _ = class_check(rotation)
    _, _, ports = source_caps(case)
    # Sewing renumbers retained source vertices in increasing order.
    raw, deleted, _ = source_caps(case)
    old_retained = sorted(set(raw) - deleted)
    cap_label = {v: i for i, v in enumerate(old_retained)}
    left = [cap_label[ports[2*i][0]] for i in range(width)]
    right = [cap_label[ports[2*i+1][0]] for i in range(width)]
    assert set(range(count)) == set(source_graph) - set(range(count, count + 4*width))
    rewired = {v: list(rotation[v]) for v in range(count)}
    for i in range(width):
        a, b = left[i], right[(i-1) % width]
        assert a != b
        # Exactly one incident edge at each cap vertex meets a deleted row.
        for v, partner in ((a, b), (b, a)):
            slots = [j for j, w in enumerate(rotation[v]) if w >= count]
            assert len(slots) == 1
            rewired[v][slots[0]] = partner
    for v in range(count):
        assert all(w == rewired[v][j] for j, w in enumerate(rotation[v]) if w < count)
    _, smaller_faces, _ = class_check(rewired)
    assert len(rotation) - len(rewired) == 4*width
    assert count == len(old_retained)
    return rotation, rewired, {
        'width': width,
        'source_vertices': len(rotation),
        'smaller_vertices': count,
        'deleted_vertices': 4*width,
        'original_retained_slots_and_edges_preserved': True,
        'source_face_lengths': dict(Counter(map(len, faces))),
        'smaller_face_lengths': dict(Counter(map(len, smaller_faces))),
        'replacement_class': 'connected bridgeless spherical simple cubic rotation',
        'wire': 'left i to right i-1',
    }


def dual_check(case, rotation):
    cap, rim, _ = exposed_cap(case, 1)
    _, inner = decompose(cap, rim)
    _, faces, labels = class_check(rotation)
    ambient = nx.Graph((labels[v,w], labels[w,v]) for v in rotation for w in rotation[v])
    outer = []
    for i, v in enumerate(rim):
        shared = (set(ambient[v]) & set(ambient[rim[i-1]])) - set(cap)
        assert len(shared) == 1
        outer.append(shared.pop())
    assert len(set(outer)) == len(rim)
    assert all(set(ambient[v]) == {rim[i-1], rim[(i+1) % len(rim)],
                                 inner[i], inner[(i+1) % len(rim)],
                                 outer[i], outer[(i+1) % len(rim)]}
               for i,v in enumerate(rim))
    identify = dict(zip(outer, inner))
    quotient = nx.Graph()
    quotient.add_nodes_from(identify.get(v,v) for v in ambient if v not in rim)
    quotient.add_edges_from((identify.get(a,a), identify.get(b,b))
                           for a,b in ambient.edges() if a not in rim and b not in rim)
    assert not list(nx.selfloop_edges(quotient))
    assert nx.is_connected(quotient) and nx.check_planarity(quotient)[0]
    assert quotient.number_of_edges() == 3*len(quotient)-6
    assert 2*len(quotient)-4 == len(rotation)-4*len(rim)
    return {'whole_layer_degree': 6, 'six_neighbour_stars_exact': True,
            'joint_identifications': len(inner), 'source_faces': len(faces),
            'quotient_vertices': len(quotient), 'quotient_edges': quotient.number_of_edges(),
            'quotient_degree_counts': dict(Counter(dict(quotient.degree()).values())),
            'quotient_planar': True}


def palette_test(case):
    raw, deleted, ports = source_caps(case)
    width = len(ports)//2
    graph = nx.Graph((v,w) for v in raw for w in raw[v])
    source_edges = sorted(tuple(sorted(e)) for e in graph.edges())
    module = 'StoppedRowChordedRepair.lean' if case['id'] == 'ChordedC32' else 'StoppedRowResidualRepair.lean'
    word = byte_word((LEAN/module).read_text(), 'reconstructedWord')
    colours = dict(zip(source_edges, word))
    assert len(colours) == len(source_edges) == len(word)
    assert all(len({colours[tuple(sorted((v,w)))] for w in raw[v]}) == 3 for v in raw)
    source_left = [colours[tuple(sorted(ports[2*i]))] for i in range(width)]
    source_right = [colours[tuple(sorted(ports[2*i+1]))] for i in range(width)]
    smaller = {tuple(sorted((a,b))):c for a,b,c in case['smaller_colouring']}
    # The previous stopping command wired left i to right i+1.
    small_left = [smaller[tuple(sorted((ports[2*i][0], ports[2*((i+1) % width)+1][0])))]
                  for i in range(width)]
    small_right = [small_left[(i-1) % width] for i in range(width)]

    def compatible(left, right):
        return [list(p) for p in permutations((1,2,3))
                if all(p[right[i]-1] == left[(i+1) % width] for i in range(width))]

    return {'existing_source_witness_palette_choices': compatible(source_left, source_right),
            'existing_previous_terminal_palette_choices': compatible(small_left, small_right),
            'scope': 'Only these two witnesses and whole-right-cap palette permutations are tested. An empty result does not refute a native terminal colouring or joint repair.'}


def replay():
    inputs = HERE/'stopped-row-command-inputs.json'
    results = []
    for case in json.loads(inputs.read_text())['cases']:
        assert hashlib.sha256(case['source_rotation'].encode()).hexdigest() == case['source_rotation_sha256']
        rotation, smaller, record = literal_stop(case)
        record.update(source=case['id'], original_short_return_lengths=short_returns(case),
                      dual=dual_check(case, rotation), native_palette_test=palette_test(case))
        assert len(smaller) == (20 if case['id'] == 'ChordedC32' else 192)
        results.append(record)
    files = [inputs, Path(__file__), LEAN/'StoppedRowChordedRepair.lean',
             LEAN/'StoppedRowResidualRepair.lean']
    return {'scope': 'Exact finite source observations; universal reductions and reconstruction are separate Lean theorems.',
            'new_colour_word_bytes': 0, 'new_colouring_searches': 0, 'controls': results,
            'sha256': {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in files}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit('Assertions are replay checks; run without Python optimization.')
    result = replay()
    if args.check:
        assert json.loads(json.dumps(result)) == json.loads((HERE/'joint-stopping-seam-replay.json').read_text())
        print('Joint stopping seam: both original controls, complete stars, planar replacements and native witness tests passed.')
    elif args.output:
        if args.output.suffix != '.json' or args.output.resolve() == (HERE/'stopped-row-command-inputs.json').resolve():
            parser.error('Output must be a JSON receipt distinct from the input.')
        args.output.write_text(json.dumps(result, indent=2)+'\n')
    else:
        print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
