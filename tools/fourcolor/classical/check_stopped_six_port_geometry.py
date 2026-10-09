#!/usr/bin/env python3
"""Replay stopping-ring coordinates and finite cap sewings independently.

The Lean theorems prove the unbounded geometric and reconstruction laws.
This check interprets the compact dart and face charts on the original
cyclic adjacency input, and tests its cap sewings at several heights.
"""
from __future__ import annotations

import argparse
import collections
import hashlib
import json
from pathlib import Path

import networkx as nx

from check_stopped_row_c32_selector import byte_word

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[2] / 'lean/mettapedia/Mettapedia/GraphTheory/FourColor'


def face_cycles(rotation):
    alpha = {(v, w): (w, v) for v, neighbours in rotation.items() for w in neighbours}
    rho = {(v, w): (v, neighbours[(i + 1) % 3])
           for v, neighbours in rotation.items() for i, w in enumerate(neighbours)}
    unseen = set(alpha)
    result = []
    while unseen:
        d = min(unseen)
        cycle = []
        while d in unseen:
            unseen.remove(d)
            cycle.append(d)
            d = rho[alpha[d]]
        assert d == cycle[0]
        result.append(cycle)
    return result


def replay():
    input_path = HERE / 'stopped-row-command-inputs.json'
    case = json.loads(input_path.read_text())['cases'][0]
    assert case['id'] == 'ChordedC32'
    raw = {i: list(map(int, word.split(',')))
           for i, word in enumerate(case['source_rotation'].split(';'))}
    row = case['row']
    cut = set(row)
    assert len(raw) == 32 and len(row) == 12 and len(cut) == 12
    alpha = [3*w + raw[w].index(v) for v, neighbours in raw.items() for w in neighbours]
    rho = [3*v + (i + 1) % 3 for v in raw for i in range(3)]
    chart_path = LEAN / 'StoppedRowC32RingOccurrence.lean'
    geometry_path = LEAN / 'StoppedRowC32Geometry.lean'
    chart = byte_word(chart_path.read_text(), 'dartWord')
    labels = byte_word(geometry_path.read_text(), 'faceWord')
    representatives = byte_word(geometry_path.read_text(), 'representativeWord')
    assert (len(chart), len(labels), len(representatives)) == (36, 96, 18)
    assert set(chart) == {3*v + i for v in row for i in range(3)}
    ports = []
    for v in row:
        outside = next(w for w in raw[v] if w not in cut)
        ports.append(3*outside + raw[outside].index(v))
    for i in range(6):
        assert alpha[chart[i]] == chart[6+i]
        assert alpha[chart[12+i]] == chart[18+i]
        assert rho[chart[24+i]] == chart[i]
        assert rho[chart[i]] == chart[18+(i-1) % 6]
        assert rho[chart[18+(i-1) % 6]] == chart[24+i]
        assert rho[chart[6+i]] == chart[12+i]
        assert rho[chart[12+i]] == chart[30+i]
        assert rho[chart[30+i]] == chart[6+i]
        assert alpha[chart[24+i]] == ports[2*i]
        assert alpha[chart[30+i]] == ports[2*i+1]
    faces = face_cycles(raw)
    assert len(faces) == 18
    for face in faces:
        darts = [3*v + raw[v].index(w) for v, w in face]
        f = labels[darts[0]]
        assert all(labels[d] == f and labels[d] != labels[alpha[d]] for d in darts)
        assert representatives[f] in darts and len(darts) in (5, 6)
    retained = sorted(set(raw) - cut)
    cap_label = {v: i for i, v in enumerate(retained)}
    third = [next(w for w in raw[v] if w not in cut) for v in row]

    def sewing(height, phase):
        rotation = {cap_label[v]: [cap_label[w] if w not in cut else None for w in raw[v]]
                    for v in retained}
        for j, v in enumerate(row):
            slot = raw[third[j]].index(v)
            i = j // 2
            if height:
                target = 20+j if j % 2 == 0 else 20+12*(height-1)+2*((i-phase) % 6)+1
            else:
                partner = 2*((i+phase) % 6)+1 if j % 2 == 0 else 2*((i-phase) % 6)
                target = cap_label[third[partner]]
            rotation[cap_label[third[j]]][slot] = target
        for h in range(height):
            for j, v in enumerate(row):
                if j % 2 == 0:
                    port = cap_label[third[j]] if h == 0 else 20+12*(h-1)+j+1
                else:
                    port = cap_label[third[2*((j//2+phase) % 6)+1]] if h == height-1 else 20+12*(h+1)+j-1
                neighbours = {row[(j-1) % 12]: 20+12*h+(j-1) % 12,
                              row[(j+1) % 12]: 20+12*h+(j+1) % 12, third[j]: port}
                rotation[20+12*h+j] = [neighbours[w] for w in raw[v]]
        graph = nx.Graph((v, w) for v, neighbours in rotation.items() for w in neighbours)
        assert all(len(set(neighbours)) == 3 and v not in neighbours
                   and all(v in rotation[w] for w in neighbours)
                   for v, neighbours in rotation.items())
        sewn_faces = face_cycles(rotation)
        assert nx.is_connected(graph) and not list(nx.bridges(graph))
        assert len(rotation) - graph.number_of_edges() + len(sewn_faces) == 2
        return {'literal_rings': height, 'attachment_phase': phase,
                'vertices': len(rotation),
                'face_lengths': dict(sorted(collections.Counter(map(len, sewn_faces)).items()))}

    checked = [sewing(h, p) for h in range(11) for p in range(6)]
    files = [input_path, chart_path, geometry_path, Path(__file__)]
    return {'scope': 'Independent finite geometry replay; unbounded supply and colouring are Lean theorems.',
            'new_geometry_chart_bytes': len(chart) + len(labels) + len(representatives),
            'source_faces': len(faces), 'source_vertices': 32,
            'sewings_checked': len(checked), 'sewings': checked,
            'zero_ring_scope': 'The six zero-ring sewings are program checks; no Lean class theorem for them is claimed here.',
            'sha256': {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in files}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit('Run without Python optimization: assertions are replay checks.')
    report = json.dumps(replay(), indent=2) + '\n'
    if args.output:
        if args.output.suffix != '.json' or args.output.resolve() == (HERE / 'stopped-row-command-inputs.json').resolve():
            parser.error('Output must be a JSON receipt distinct from the replay input.')
        args.output.write_text(report)
    else:
        print(report, end='')


if __name__ == '__main__':
    main()
