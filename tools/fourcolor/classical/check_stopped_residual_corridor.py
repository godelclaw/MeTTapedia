#!/usr/bin/env python3
"""Independently replay residual ring charts, sewings and cap growth.

Finite geometry observations are separate from the Lean family theorems.
This program neither searches for colourings nor assumes a cap repair.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re

import networkx as nx

from check_stopped_row_c32_selector import byte_word
from check_stopped_six_port_geometry import face_cycles

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[2] / 'lean/mettapedia/Mettapedia/GraphTheory/FourColor'


def sewing(case, height, phase):
    raw = {i: list(map(int, word.split(',')))
           for i, word in enumerate(case['source_rotation'].split(';'))}
    row = case['row']
    cut = set(row)
    width = len(row) // 2
    retained = sorted(set(raw) - cut)
    cap_label = {v: i for i, v in enumerate(retained)}
    count = len(retained)
    third = [next(w for w in raw[v] if w not in cut) for v in row]
    rotation = {cap_label[v]: [cap_label[w] if w not in cut else None for w in raw[v]]
                for v in retained}
    for j, v in enumerate(row):
        i = j // 2
        target = (count+j if j % 2 == 0 else
                  count+2*width*(height-1)+2*((i-phase) % width)+1)
        rotation[cap_label[third[j]]][raw[third[j]].index(v)] = target
    for h in range(height):
        for j, v in enumerate(row):
            if j % 2 == 0:
                port = cap_label[third[j]] if h == 0 else count+2*width*(h-1)+j+1
            else:
                port = (cap_label[third[2*((j//2+phase) % width)+1]] if h == height-1 else
                        count+2*width*(h+1)+j-1)
            neighbours = {row[(j-1) % (2*width)]: count+2*width*h+(j-1) % (2*width),
                          row[(j+1) % (2*width)]: count+2*width*h+(j+1) % (2*width),
                          third[j]: port}
            rotation[count+2*width*h+j] = [neighbours[w] for w in raw[v]]
    if height == 1 and phase == 0:
        relabel = cap_label | {v: count+j for j, v in enumerate(row)}
        assert rotation == {relabel[v]: [relabel[w] for w in ws] for v, ws in raw.items()}
    return rotation, count, width


def class_check(rotation):
    assert all(len(set(ws)) == 3 and v not in ws and
               all(v in rotation[w] for w in ws) for v, ws in rotation.items())
    graph = nx.Graph((v, w) for v, ws in rotation.items() for w in ws)
    faces = face_cycles(rotation)
    assert nx.is_connected(graph) and not list(nx.bridges(graph))
    assert len(rotation)-graph.number_of_edges()+len(faces) == 2
    labels = {d: f for f, face in enumerate(faces) for d in face}
    assert all(labels[v, w] != labels[w, v] for v, ws in rotation.items() for w in ws)
    return graph, faces, labels


def ring_chart(case):
    raw = [list(map(int, word.split(','))) for word in case['source_rotation'].split(';')]
    row = case['row']
    text = (LEAN / 'StoppedResidualRingOccurrence.lean').read_text()
    pages = re.findall(r'def dartTablePage\d+ : ByteArray := ByteArray\.mk #\[(.*?)\]', text, re.S)
    packed = [int(x) for page in pages for x in re.findall(r'\d+', page)]
    darts = [packed[i]+256*packed[i+1] for i in range(0, len(packed), 2)]
    inverse = byte_word(text, 'inverseDartWord')
    assert len(darts) == 108 and len(inverse) == 684
    assert set(darts) == {3*v+i for v in row for i in range(3)}
    alpha = [3*w+raw[w].index(v) for v, ws in enumerate(raw) for w in ws]
    rho = [3*v+(i+1) % 3 for v in range(228) for i in range(3)]
    assert all(inverse[d] == i for i, d in enumerate(darts))
    for i in range(18):
        assert alpha[darts[i]] == darts[18+i]
        assert alpha[darts[36+i]] == darts[54+i]
        assert rho[darts[72+i]] == darts[i]
        assert rho[darts[i]] == darts[54+(i-1) % 18]
        assert rho[darts[54+i]] == darts[72+(i+1) % 18]
        assert rho[darts[18+i]] == darts[36+i]
        assert rho[darts[36+i]] == darts[90+i]
        assert rho[darts[90+i]] == darts[18+i]
    return len(packed)+len(inverse)


def replay():
    input_path = HERE / 'stopped-row-command-inputs.json'
    cases = json.loads(input_path.read_text())['cases']
    residual = next(c for c in cases if c['id'] == 'Residual228')
    chart_bytes = ring_chart(residual)
    observations = []
    for case in cases:
        assert hashlib.sha256(case['source_rotation'].encode()).hexdigest() == case['source_rotation_sha256']
        results = []
        for height in range(1, 7):
            for phase in range(len(case['row'])//2):
                rotation, count, width = sewing(case, height, phase)
                _, faces, _ = class_check(rotation)
                assert len(rotation) == count+2*width*height
                results.append(dict(Counter(map(len, faces))))
        observations.append({'case': case['id'], 'sewings_checked': len(results),
                             'all_faces_5_or_6': all(set(r) <= {5, 6} for r in results)})
    rotation, count, width = sewing(residual, 2, 0)
    graph, faces, labels = class_check(rotation)
    cut = set(range(count, count+2*width))
    caps = sorted(nx.connected_components(graph.subgraph(set(graph)-cut)), key=len)
    assert [len(vs) for vs in caps] == [96, 132]
    dual = nx.Graph()
    for v in caps[1]:
        for w in rotation[v]:
            dual.add_edge(labels[v, w], labels[w, v])
    assert len(dual) == 76 and dual.number_of_edges() == 207
    assert min(dict(dual.degree()).values()) == 4
    assert set(nx.k_core(dual, 4)) == set(dual)
    files = [input_path, LEAN / 'StoppedResidualRingOccurrence.lean', Path(__file__)]
    return {'scope': 'Independent finite geometry replay; no colouring or general impossibility claim.',
            'new_geometry_chart_bytes': chart_bytes, 'source_rotation_recovered_exactly': True,
            'sewings': observations,
            'first_ring_growth': {'source_vertices': len(rotation), 'source_faces': len(faces),
                                  'source_face_lengths': dict(Counter(map(len, faces))),
                                  'grown_cap_vertices': 132, 'face_vertices': len(dual),
                                  'face_edges': dual.number_of_edges(),
                                  'face_degree_counts': dict(Counter(dict(dual.degree()).values())),
                                  'minimum_degree': 4,
                                  'failed_assertion': 'Ring growth preserves three-neighbour elimination.'},
            'sha256': {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in files}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit('Run without Python optimization: assertions are replay checks.')
    report = json.dumps(replay(), indent=2)+'\n'
    if args.output:
        if args.output.suffix != '.json' or args.output.resolve() == (HERE / 'stopped-row-command-inputs.json').resolve():
            parser.error('Output must be a JSON receipt distinct from the replay input.')
        args.output.write_text(report)
    else:
        print(report, end='')


if __name__ == '__main__':
    main()
