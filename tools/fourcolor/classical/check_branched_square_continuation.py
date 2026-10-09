#!/usr/bin/env python3
"""Replay finite geometric continuations of the branched pentagonal controls.

The local square and triangle operations are performed on complete rotation
systems. These program checks establish neither Lean occurrence supply nor
a general normalization theorem. Colouring reconstruction has separate Lean
statements and explicit geometric hypotheses.
"""
from collections import Counter
import argparse
import json
from pathlib import Path

from check_branched_constructor_repair import C20_ROTATION, insert, expanded_layout, class_check, rotation_hash
from check_branched_corner_supply import template, identify

HERE = Path(__file__).resolve().parent


def path_replace(rotation, inside, reading):
    nodes = list(range(max(rotation)+1, max(rotation)+6))
    owners = [0,0,1,2,3,4,4]
    outer = [w for v,w in reading['ordered_ports']]
    new = {v:list(ns) for v,ns in rotation.items() if v not in inside}
    for k,(v,w) in enumerate(reading['ordered_ports']):
        new[w][new[w].index(v)] = nodes[owners[k]]
    a,b,c,d,e = nodes
    new.update({a:[b,outer[0],outer[1]], b:[a,outer[2],c],
                c:[b,outer[3],d], d:[c,outer[4],e], e:[d,outer[5],outer[6]]})
    class_check(new)
    return new


def local_reductions(rotation):
    _,faces,_ = class_check(rotation)
    for face in faces:
        if len(face) not in (3,4):
            continue
        corners = [v for v,w in face]
        if len(set(corners)) != len(corners):
            continue
        ports = [(v,w) for v in corners for w in rotation[v] if w not in corners]
        if len(ports) != len(corners):
            continue
        if len(corners) == 3:
            new_vertex = max(rotation)+1
            for sign in (1,-1):
                target = {v:list(ns) for v,ns in rotation.items() if v not in corners}
                for v,w in ports:
                    target[w][target[w].index(v)] = new_vertex
                target[new_vertex] = [w for v,w in ports][::sign]
                try:
                    class_check(target)
                    yield target, dict(operation='triangle contraction', corners=corners,
                                       ordered_ports=ports, direction=sign, new_vertex=new_vertex)
                except AssertionError:
                    pass
        else:
            for pairs in (((0,1),(2,3)), ((0,3),(1,2))):
                target = {v:list(ns) for v,ns in rotation.items() if v not in corners}
                try:
                    for i,j in pairs:
                        v,w = ports[i]; x,y = ports[j]
                        target[w][target[w].index(v)] = y
                        target[y][target[y].index(x)] = w
                    class_check(target)
                    yield target, dict(operation='square smoothing', corners=corners,
                                       ordered_ports=ports, pairs=pairs)
                except (AssertionError, ValueError):
                    pass


def normalize(rotation):
    trace = []
    while len(rotation) > 4:
        candidates = list(local_reductions(rotation))
        if not candidates:
            break
        def score(item):
            _,faces,_ = class_check(item[0])
            return max(map(len,faces)), sum(len(f) < 5 for f in faces), len(item[0])
        target, step = min(candidates, key=score)
        step['source_rotation_sha256'] = rotation_hash(rotation)
        step['target_rotation_sha256'] = rotation_hash(target)
        step['vertices_before'] = len(rotation)
        step['vertices_after'] = len(target)
        step['face_counts_after'] = dict(Counter(map(len,class_check(target)[1])))
        assert len(target) < len(rotation)
        trace.append(step)
        rotation = target
    return rotation, trace


def replay():
    records = json.loads((HERE/'branched-constructor-repair-replay.json').read_text())['cases']
    piece = template('MixedDiamondTangle',32,7)
    rotation = {i:list(ns) for i,ns in enumerate(C20_ROTATION)}
    cases = []
    for record in records:
        assert rotation_hash(rotation) == record['source_rotation_sha256']
        rotation,rim = insert(rotation, record['old_path'], record['ordered_ports'],
                              expanded_layout(record['old_path'],record['ordered_ports']))
        assert rotation_hash(rotation) == record['target_rotation_sha256']
        _,faces,labels = class_check(rotation)
        native = [rim[(i+6)%12] for i in range(12)]
        closing = faces[labels[(native[3],native[4])]]
        if len(closing) != 5:
            continue
        inside = set(native) | {v for d in closing for v in d}
        reading = identify(rotation,inside,piece)
        assert reading and len(inside) == 13
        smaller = path_replace(rotation,inside,reading)
        assert len(smaller)+8 == len(rotation)
        terminal,steps = normalize(smaller)
        sizes = set(map(len, class_check(terminal)[1]))
        assert (len(terminal) == 4 and sizes == {3}) or sizes <= {5,6}
        result = dict(source_vertices=len(rotation),mixed_replacement_vertices=len(smaller),
                      normalization_steps=steps,terminal_vertices=len(terminal),
                      terminal_rotation=terminal,
                      terminal_faces=dict(Counter(map(len,class_check(terminal)[1]))))
        cases.append(result)
    assert [(x['source_vertices'], x['terminal_vertices']) for x in cases] == [(26,4),(38,20),(44,30)]
    return dict(scope='Independent finite geometry; no general or Lean normalization/supply theorem.',
                input='The three pentagonal controls from the preserved overlapping B00 constructions.',
                geometry='Every actual intermediate rotation is simple, cubic, connected, bridgeless and spherical.',
                lean_square_reconstruction='GoertzelV24FacialSquareReconstruction.every_smaller_input',
                lean_composed_reconstruction='BranchedCornerSquareContinuation.every_second_input',
                applicability='The Lean square theorem retains explicit well-formedness and seam-endpoint guards; these fixtures are not Lean consumers yet.',
                cases=cases, catalogue_entries_removed=0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data = json.loads(json.dumps(replay()))
    receipt = HERE / 'branched-square-continuation-replay.json'
    if args.check:
        assert data == json.loads(receipt.read_text())
    else:
        receipt.write_text(json.dumps(data,indent=2)+'\n')
    for case in data['cases']:
        counts = [case['source_vertices'],case['mixed_replacement_vertices']]
        counts += [s['vertices_after'] for s in case['normalization_steps']]
        print('Geometric control: '+ ' -> '.join(map(str,counts)))


if __name__ == '__main__':
    main()
