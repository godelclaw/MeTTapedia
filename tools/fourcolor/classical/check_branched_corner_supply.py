#!/usr/bin/env python3
"""Check literal pentagonal and hexagonal B00 closing controls.

These finite geometry checks locate complete mixed- or joint-diamond cores
in the preserved overlapping constructions. They do not certify unbounded
supply, repair histories or the coupled replacement's induction inputs.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re

import networkx as nx

from check_branched_constructor_repair import (
    C20_ROTATION, class_check, expanded_layout, insert, rotation_hash,
)

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
SOURCE = ROOT / 'lean/fourcolor-classical/MettapediaFourColor'


def template(name, interior, boundary):
    source = (SOURCE / (name + '.lean')).read_text()
    def code(label):
        literal = re.search(r'def ' + label + r' : String := ("(?:[^"\\]|\\.)*")', source)
        assert literal
        return [ord(c)-65 for c in json.loads(literal.group(1))]
    return dict(interior=interior, boundary=boundary, vertex=code('vertexCodes'),
                rho=code('rotationCodes'), alpha=code('alphaCodes'),
                source_sha256=hashlib.sha256(source.encode()).hexdigest())


def identify(rotation, inside, piece):
    darts = {(v, w) for v in inside for w in rotation[v]}
    exposed = sorted(d for d in darts if d[1] not in inside)
    if len(darts) != len(piece['vertex']) or len(exposed) != piece['boundary']:
        return None
    def rho(d):
        v, w = d
        return v, rotation[v][(rotation[v].index(w)+1) % 3]
    for root in exposed:
        reading = {piece['interior']: root}
        todo = [piece['interior']]
        valid = True
        while todo and valid:
            a = todo.pop()
            d = reading[a]
            internal = a < piece['interior']
            if internal != (d[1] in inside):
                valid = False
                break
            following = [(piece['rho'][a], rho(d))]
            if internal:
                following.append((piece['alpha'][a], d[::-1]))
            for b, target in following:
                if b in reading:
                    if reading[b] != target:
                        valid = False
                        break
                else:
                    reading[b] = target
                    todo.append(b)
        if not valid or set(reading.values()) != darts:
            continue
        vertices = {}
        for a, d in reading.items():
            v = piece['vertex'][a]
            if v in vertices and vertices[v] != d[0]:
                valid = False
                break
            vertices[v] = d[0]
        if valid and len(set(vertices.values())) == len(inside):
            return dict(vertices=[vertices[i] for i in range(len(inside))],
                        internal_darts=[reading[i] for i in range(piece['interior'])],
                        ordered_ports=[reading[piece['interior']+i]
                                       for i in range(piece['boundary'])])
    return None


def replace_with_path(rotation, inside, reading):
    # SevenPortTree: ports at vertices 0,0,1,2,3,4,4. Its endpoint stars
    # are [interior, first port, second port]; middle stars retain one port.
    new_vertices = list(range(max(rotation)+1, max(rotation)+6))
    port_owner = [0, 0, 1, 2, 3, 4, 4]
    outer = [w for _, w in reading['ordered_ports']]
    new = {v: list(ws) for v, ws in rotation.items() if v not in inside}
    for p, (v, w) in enumerate(reading['ordered_ports']):
        new[w][new[w].index(v)] = new_vertices[port_owner[p]]
    a, b, c, d, e = new_vertices
    new.update({a: [b, outer[0], outer[1]], b: [a, outer[2], c],
                c: [b, outer[3], d], d: [c, outer[4], e],
                e: [d, outer[5], outer[6]]})
    _, faces, _ = class_check(new)
    assert len(new)+8 == len(rotation)
    return dict(vertices=len(new), face_counts=dict(Counter(map(len, faces))))


def replay():
    records = json.loads((HERE / 'branched-constructor-repair-replay.json').read_text())['cases']
    pieces = {5: template('MixedDiamondTangle', 32, 7),
              6: template('JointDiamondTangle', 34, 8)}
    rotation = {v: list(ws) for v, ws in enumerate(C20_ROTATION)}
    results = []
    for record in records:
        assert rotation_hash(rotation) == record['source_rotation_sha256']
        path = record['old_path']
        ports = record['ordered_ports']
        layout = expanded_layout(path, ports)
        assert list(layout[1]) == record['port_positions']
        rotation, rim = insert(rotation, path, ports, layout)
        assert rotation_hash(rotation) == record['target_rotation_sha256']
        _, faces, labels = class_check(rotation)
        # The complete B00 rim is in the native order after a six-place shift.
        native = [rim[(i+6) % 12] for i in range(12)]
        root = native[3], native[4]
        closing = faces[labels[root]]
        assert len(closing) in pieces
        inside = set(native) | {v for dart in closing for v in dart}
        piece = pieces[len(closing)]
        expected = 13 if len(closing) == 5 else 14
        assert len(inside) == expected
        reading = identify(rotation, inside, piece)
        assert reading, 'The complete literal closing does not match its proposed embedded piece.'
        exterior = set(rotation)-inside
        graph = nx.Graph()
        graph.add_nodes_from(rotation)
        graph.add_edges_from((v,w) for v in rotation for w in rotation[v])
        assert nx.is_connected(graph.subgraph(exterior))
        item = dict(step=record['step'], source_vertices=len(rotation),
                    closing_face_length=len(closing), patch_vertices=expected,
                    piece='mixed diamond' if len(closing) == 5 else 'joint diamond',
                    original_chords_retained=True, complete_incidence_and_rotation=True,
                    exterior_connected=True, reading=reading)
        if len(closing) == 5:
            item['five_vertex_replacement'] = replace_with_path(rotation, inside, reading)
        else:
            item['remaining_contract'] = 'Coupled wiring, wire separation and a permitted smaller colouring.'
        results.append(item)
    assert {x['closing_face_length'] for x in results} == {5,6}
    return dict(scope='Independent finite geometry checks; no unbounded or Lean supply theorem.',
                inputs='The five preserved overlapping B00 constructions.',
                template_source_sha256={str(k):p['source_sha256'] for k,p in pieces.items()},
                cases=results, pentagonal_cases=sum(x['closing_face_length']==5 for x in results),
                hexagonal_cases=sum(x['closing_face_length']==6 for x in results),
                catalogue_entries_removed=0, original_certificate_dependencies_removed=0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    # Compare the replay in its persisted JSON representation: dart pairs
    # become lists, and face-length dictionary keys become strings.
    data = json.loads(json.dumps(replay()))
    receipt = HERE / 'branched-corner-supply-replay.json'
    if args.check:
        assert data == json.loads(receipt.read_text())
    else:
        receipt.write_text(json.dumps(data, indent=2)+'\n')
    print(f"Geometry: {data['pentagonal_cases']} mixed-diamond and "
          f"{data['hexagonal_cases']} joint-diamond closings; complete darts checked.")


if __name__ == '__main__':
    main()
