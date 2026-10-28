#!/usr/bin/env python3
"""Replay two physical switch histories with indistinguishable initial summaries.

The inputs are the small rotation systems and fields in the Lean sources.
Connectivity is recomputed by graph search, independently of the component
walk certificates used by Lean. This refutes one exact observation update;
it does not refute strip reducibility or richer exterior observations.
"""

import argparse
import ast
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import re

from audit_capped_triangle_strip import geometry

if not __debug__:
    raise SystemExit('Run without Python optimization: assertions are audit checks.')

PAIRS = list(combinations(range(4), 2))
HOLE = 9
BOUNDARY = tuple(range(9))
CORE = (9, 11, 10, 12, 13)


def vector(source, name):
    match = re.search(r'\bdef ' + name + r'\b.*?:=\s*!(\[.*?\])(?=\n)', source, re.S)
    assert match is not None, name
    return ast.literal_eval(re.sub(r'c([0-3])', r'\1', match[1]))


def field(source, name, after):
    match = re.search(r'\bdef ' + name + r'\b.*?\| ' + str(after).lower() +
                      r' => !(\[.*?\])', source, re.S)
    assert match is not None, name
    return ast.literal_eval(re.sub(r'c([0-3])', r'\1', match[1]))


def encoded(source, name):
    match = re.search(r'\bdef ' + name + r'\b.*?:=(.*?)(?=\n(?:private )?def )',
                      source, re.S)
    assert match is not None, name
    return [ord(c) - 65 for block in re.findall(r'"([A-Z]*)"', match[1]) for c in block]


def component(rows, values, pair, root, vertices):
    if root not in vertices or values[root] not in pair:
        return set()
    seen, todo = {root}, [root]
    while todo:
        u = todo.pop()
        for v in rows[u]:
            if v in vertices and values[v] in pair and v not in seen:
                seen.add(v)
                todo.append(v)
    return seen


def switch(rows, before, pair, root):
    selected = component(rows, before, pair, root, set(range(len(rows))) - {HOLE})
    assert selected
    after = list(before)
    for v in selected:
        after[v] = pair[1] if before[v] == pair[0] else pair[0]
    assert proper(rows, after)
    return after, selected


def proper(rows, values):
    return len(values) == len(rows) and all(0 <= c < 4 for c in values) and all(
        values[u] != values[v] for u, ns in enumerate(rows) for v in ns
        if u != HOLE and v != HOLE)


def rotation(rows):
    n = len(rows)
    darts = {(u, v) for u, ns in enumerate(rows) for v in ns}
    assert all(len(ns) == len(set(ns)) and u not in ns for u, ns in enumerate(rows))
    assert {(v, u) for u, v in darts} == darts
    assert all(0 <= v < n for _, v in darts)
    seen, todo = {0}, [0]
    while todo:
        for v in rows[todo.pop()]:
            if v not in seen:
                seen.add(v)
                todo.append(v)
    assert len(seen) == n
    unvisited, faces = set(darts), []
    while unvisited:
        start, d, face = min(unvisited), min(unvisited), []
        while d not in face:
            face.append(d)
            unvisited.remove(d)
            u, v = d
            d = (v, rows[v][(rows[v].index(u) + 1) % len(rows[v])])
        assert d == start and len(face) == 3
        faces.append(face)
    assert n - len(darts) // 2 + len(faces) == 2
    return dict(vertices=n, darts=len(darts), triangular_faces=len(faces), euler=2,
                minimum_degree=min(map(len, rows)))


def observation(rows, values):
    exterior = set(BOUNDARY) | set(range(14, len(rows)))
    relations = tuple(tuple(tuple(j in component(rows, values, pair, i, exterior)
                                 for j in BOUNDARY) for i in BOUNDARY) for pair in PAIRS)
    return tuple(values[i] for i in BOUNDARY), tuple(values[i] for i in range(10, 14)), relations


def replay_component_certificates(source, tag, rows, fields):
    exterior = list(BOUNDARY) + list(range(14, len(rows)))
    lengths = encoded(source, 'chainLengths' + tag)
    entries = encoded(source, 'chainValues' + tag)
    width = 2 * len(exterior) - 1
    assert len(lengths) == 108 and len(entries) == 108 * width
    checked = 0
    for after, values in enumerate(fields):
        for p, pair in enumerate(PAIRS):
            for root in BOUNDARY:
                index = 54 * after + 9 * p + root
                assert 0 <= lengths[index] <= width
                codes = entries[width * index:width * index + lengths[index]]
                assert all(0 <= code < len(exterior) for code in codes)
                walk = [exterior[code] for code in codes]
                actual = component(rows, values, pair, root, set(exterior))
                assert set(walk) == actual
                assert all(v in rows[u] for u, v in zip(walk, walk[1:]))
                checked += 1
    return checked


def main():
    root = Path(__file__).resolve().parents[3]
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    modules = ['JointComponentUpdateObstruction', 'JointComponentUpdateHistory',
               'JointComponentUpdateAudit']
    paths = {name: root / 'lean/fourcolor-classical/MettapediaFourColor' / (name + '.lean')
             for name in modules}
    source = paths[modules[0]].read_text()
    history = paths[modules[1]].read_text()
    graphs = {tag: vector(source, 'stars' + tag) for tag in 'AB'}
    fields = {tag: [field(source, 'values' + tag, phase) for phase in (False, True)]
              for tag in 'AB'}
    final = {tag: vector(history, 'finalValues' + tag) for tag in 'AB'}
    spheres = {tag: rotation(rows) for tag, rows in graphs.items()}
    disk = geometry('L')
    for tag, rows in graphs.items():
        for v in CORE:
            expected = disk['stars'][v]
            assert len(rows[v]) == len(expected)
            start = expected.index(rows[v][0])
            assert rows[v] == expected[start:] + expected[:start]
        assert [len(rows[v]) for v in CORE] == [5, 6, 6, 6, 5]
        assert all(proper(rows, values) for values in fields[tag] + [final[tag]])
        assert all(set(values[v] for v in rows[HOLE]) == set(range(4))
                   for values in fields[tag])
    assert all(graphs['A'][v] == graphs['B'][v] for v in CORE)
    assert all(fields['A'][phase] == fields['B'][phase][:-1] for phase in (0, 1))
    before = {tag: observation(graphs[tag], fields[tag][0]) for tag in 'AB'}
    after = {tag: observation(graphs[tag], fields[tag][1]) for tag in 'AB'}
    assert before['A'] == before['B']
    assert after['A'] != after['B']
    assert after['A'][2][2][2][6] and not after['B'][2][2][2][6]
    assert all(after['A'][i] == after['B'][i] for i in (0, 1))
    first, second = {}, {}
    certificate_walks = {}
    for tag, rows in graphs.items():
        actual, first[tag] = switch(rows, fields[tag][0], (0, 2), 0)
        assert actual == fields[tag][1]
        actual, second[tag] = switch(rows, actual, (1, 2), 1)
        assert actual == final[tag]
        certificate_walks[tag] = replay_component_certificates(source, tag, rows, fields[tag])
    assert first['A'] == first['B'] == {0, 4, 6, 11, 12, 13}
    assert second['A'] == {0, 1, 8}
    assert second['B'] == {0, 1, 3, 4, 5, 8, 12, 15}
    assert (final['A'][3], final['B'][3]) == (1, 2)
    result = dict(status='EXACT_PHYSICAL_COMPONENT_UPDATE_REPLAY', spheres=spheres,
                  strip_core_order=CORE, strip_core_degrees=[5, 6, 6, 6, 5], hole=HOLE,
                  equal_initial_boundary_core_and_all_six_pair_relations=True,
                  component_walk_certificates_checked=certificate_walks,
                  first_switch=dict(pair=[0, 2], root=0,
                                    components={tag: sorted(c) for tag, c in first.items()}),
                  changed_connection=dict(pair=[0, 3], ports=[2, 6], A=True, B=False),
                  second_switch=dict(pair=[1, 2], root=1,
                                     components={tag: sorted(c) for tag, c in second.items()}),
                  final_port_three=dict(A=1, B=2),
                  source_sha256={name: sha256(path.read_bytes()).hexdigest()
                                 for name, path in paths.items()},
                  scope='Exact current-observation update fails; no strip repair or minimal-counterexample refutation.',
                  original_certificates_removed=0)
    text = json.dumps(result, indent=2) + '\n'
    if args.output:
        args.output.write_text(text)
    print(text, end='')


if __name__ == '__main__':
    main()
