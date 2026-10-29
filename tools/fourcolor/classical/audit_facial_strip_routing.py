#!/usr/bin/env python3
"""Replay actual face-and-degree strip constructors independently of Lean.

The existing straight and bent spheres are rebuilt from their triangle
geometry. For every new vertex the complete cyclic face, degree, freshness
and all adjacencies to the preceding core are checked. No star table or
colouring answers are added for the strip theorem.
"""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re

from audit_facial_hole_mobility import sphere

if not __debug__:
    raise SystemExit('Run without Python optimization: assertions are audit checks.')


def construction(source, name):
    match = re.search(r'def ' + name + r'Construction\b(.*?)(?=\ntheorem )',
                      source, re.S)
    assert match is not None, name
    body = match[1]
    start = re.search(r'let base : Chain \w+ (\d+) (\d+)', body)
    assert start is not None
    steps = []
    for attach in re.finditer(r'Chain\.attach \w+ (\d+)(.*?)(true|false)(?=\n|$)',
                              body, re.S):
        vertex, text, turn = int(attach[1]), attach[2], attach[3]
        corner = re.search(name + r'_corner (\d+) (\d+) (\d+)', text)
        assert corner is not None and int(corner[1]) == vertex
        degree = re.search(r'Or\.(inl|inr) \(degree_of_rows ' + name + r'Rows (\d+) ([56])', text)
        assert degree is not None and int(degree[2]) == vertex
        assert int(degree[3]) == (5 if degree[1] == 'inl' else 6)
        steps.append(dict(vertex=vertex, corner=[int(corner[2]), int(corner[3])],
                          degree=5 if degree[1] == 'inl' else 6, turn_left=turn == 'true'))
    assert steps
    return [int(start[1]), int(start[2])], steps


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[3]
    directory = root / 'lean/fourcolor-classical/MettapediaFourColor'
    names = ['FacialStripRouting', 'FacialStripRerooting',
             'FacialStripRoutingExamples', 'FacialStripRoutingAudit']
    source = (directory / 'FacialStripRoutingExamples.lean').read_text()
    consumers = []
    for name, turns in [('straight', 'L'), ('bent', 'LL')]:
        rows, core, darts = sphere(turns)
        start, steps = construction(source, name)
        u, v = start
        assert v in rows[u]
        seen = {u, v}
        trace = []
        for step in steps:
            w = step['vertex']
            assert w not in seen
            assert set(step['corner']) == {u, v}
            a, b = step['corner']
            assert a in rows[w] and rows[w][(rows[w].index(a) + 1) % len(rows[w])] == b
            assert len(rows[w]) == step['degree'] in (5, 6)
            assert set(rows[w]) & seen == {u, v}
            trace.append(dict(step, old_frontier=[u, v],
                              new_core_neighbours=sorted(set(rows[w]) & seen)))
            seen.add(w)
            u, v = (u, w) if step['turn_left'] else (w, v)
            assert v in rows[u]
        assert seen == set(core)
        assert len(seen) == len(steps) + 2
        consumers.append(dict(consumer=name, vertices=len(rows), darts=darts,
                              starting_edge=start, exact_core=core, construction=trace,
                              final_frontier=[u, v],
                              maximum_hole_exchanges=len(steps),
                              maximum_actual_component_switches=len(steps) + 1))
    result = dict(status='EXACT_NATIVE_FACIAL_STRIP_CONSTRUCTION_REPLAY', consumers=consumers,
                  source_sha256={name: sha256((directory / (name + '.lean')).read_bytes()).hexdigest()
                                 for name in names},
                  original_certificates_removed=0,
                  uniform_finishing_claimed=False,
                  scope='An arbitrary-length actual facial triangle constructor supplies complete-star geometry and whole-field routing to its initial edge. Two native constructions are replayed. Finishing, global occurrence supply and strict dart reduction are separate obligations.')
    text = json.dumps(result, indent=2) + '\n'
    if args.output:
        args.output.write_text(text)
    print(text, end='')


if __name__ == '__main__':
    main()
