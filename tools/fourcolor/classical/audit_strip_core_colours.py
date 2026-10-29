#!/usr/bin/env python3
"""Replay a physical obstruction to a three-colour strip-core finishing set.

The Lean proof uses a symbolic colour argument. This independent replay
checks the sphere, exact strip stars, all normalized complete colourings
and the two whole-component switches. It stores no colouring-answer table.
"""

import argparse
import ast
from hashlib import sha256
import json
from pathlib import Path
import re

from audit_capped_triangle_strip import geometry
from audit_joint_component_update import rotation

if not __debug__:
    raise SystemExit('Run without Python optimization: assertions are audit checks.')


def vector(source, name):
    match = re.search(r'\bdef ' + name + r'\b.*?:=\s*!(\[.*?\])(?=\n)',
                      source, re.S)
    assert match is not None, name
    return ast.literal_eval(re.sub(r'c([0-3])', r'\1', match[1]).replace('!', ''))


def cyclic_equal(left, right):
    return len(left) == len(right) and any(
        left == right[i:] + right[:i] for i in range(len(right)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[3]
    directory = root / 'lean/fourcolor-classical/MettapediaFourColor'
    names = ['StripCoreColourObstruction', 'StripCoreColourObstructionAudit']
    source = (directory / (names[0] + '.lean')).read_text()
    rows, core = vector(source, 'stars'), vector(source, 'core')
    values, pairs = vector(source, 'values'), vector(source, 'pairs')
    roots, chains = vector(source, 'roots'), vector(source, 'chains')
    hole = 10
    assert core == [9, 10, 11, 12, 13] and len(rows) == 14
    sphere = rotation(rows)
    strip = geometry('L')
    assert strip['core'] == core
    for v in core:
        assert cyclic_equal(rows[v], strip['stars'][v])
    assert [len(rows[v]) for v in (9, 11, 10, 12, 13)] == [5, 6, 6, 6, 5]
    assert {values[0][v] for v in core if v != hole} == {2, 3}
    for field in values:
        assert all(0 <= c < 4 for c in field)
        assert all(field[u] != field[v] for u, ns in enumerate(rows)
                   for v in ns if u != hole and v != hole)
    assert {values[0][v] for v in rows[hole]} == set(range(4))

    # Fix one facial triangle, removing only the global colour permutation.
    field = [-1] * len(rows)
    field[9], field[10], field[11] = 0, 1, 2
    count = 0

    def visit():
        nonlocal count
        choices = [(set(range(4)) - {field[v] for v in ns}, u)
                   for u, ns in enumerate(rows) if field[u] == -1]
        if not choices:
            assert {field[v] for v in core} == set(range(4))
            count += 1
            return
        available, u = min(choices, key=lambda item: (len(item[0]), item[1]))
        for colour in sorted(available):
            field[u] = colour
            visit()
        field[u] = -1

    visit()
    assert count > 0
    switches = []
    for i, (pair, root_vertex, chain) in enumerate(zip(pairs, roots, chains)):
        # Both stored tours avoid the deleted vertex; their Fin coordinates
        # consequently agree with the native vertex numbers.
        assert all(v < hole for v in chain)
        seen, todo = {root_vertex}, [root_vertex]
        assert values[i][root_vertex] in pair
        while todo:
            for v in rows[todo.pop()]:
                if v != hole and values[i][v] in pair and v not in seen:
                    seen.add(v)
                    todo.append(v)
        assert set(chain) == seen
        assert all(v in rows[u] for u, v in zip(chain, chain[1:]))
        after = [sum(pair) - c if v in seen else c
                 for v, c in enumerate(values[i])]
        assert all(after[v] == values[i + 1][v] for v in range(len(rows)) if v != hole)
        switches.append(dict(pair=pair, component=sorted(seen), tour=chain))
    whole = values[2]
    assert all(whole[u] != whole[v] for u, ns in enumerate(rows) for v in ns)
    result = dict(status='PHYSICAL_STRIP_CORE_COLOUR_OBSTRUCTION_REPLAY',
                  sphere=sphere, core=core, prescribed_degrees=[5, 6, 6, 6, 5],
                  normalized_complete_colourings=count,
                  complete_core_colour_count=4, initial_partial_core_colour_count=2,
                  actual_switches=switches, literal_fill_colour=whole[hole],
                  source_sha256={name: sha256((directory / (name + '.lean')).read_bytes()).hexdigest()
                                 for name in names},
                  original_certificates_removed=0,
                  scope='The three-colour-core finishing domain fails in this actual sphere. Two actual component switches still repair the field. This is not a strip reducibility or minimal-counterexample obstruction; a final completed macro may decrease the proposed potential.')
    text = json.dumps(result, indent=2) + '\n'
    if args.output:
        args.output.write_text(text)
    print(text, end='')


if __name__ == '__main__':
    main()
