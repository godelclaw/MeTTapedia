#!/usr/bin/env python3
"""Replay whole-field batch transport on the existing strip and fan spheres.

Lean supplies the graph-uniform identity and the facial five-star bound.
This independent replay checks every batch for pairs containing the moved
colour in two saved fields,
and retains the degree-six two-correction example as a negative control.
"""

from argparse import ArgumentParser
from hashlib import sha256
from itertools import product
from pathlib import Path
import json

from audit_joint_component_update import rotation, vector
from audit_strip_core_colours import vector as nested_vector
from bounded_fan_geometry import extend


if not __debug__:
    raise SystemExit('Run without optimization: assertions are audit checks.')


def components(rows, field, hole, pair):
    unseen = {v for v, c in enumerate(field) if v != hole and c in pair}
    out = []
    while unseen:
        root = min(unseen)
        seen, todo = {root}, [root]
        unseen.remove(root)
        while todo:
            for v in rows[todo.pop()]:
                if v in unseen:
                    unseen.remove(v)
                    seen.add(v)
                    todo.append(v)
        out.append(seen)
    return out


def proper(rows, field, hole):
    return all(field[u] != field[v] for u, ns in enumerate(rows) for v in ns
               if u != hole and v != hole)


def switch(field, selected, a, b):
    return [b if v in selected and c == a else a if v in selected and c == b else c
            for v, c in enumerate(field)]


def exchange(rows, field, hole, next_vertex):
    assert sum(field[x] == field[next_vertex] for x in rows[hole]) == 1
    result = list(field)
    result[hole], result[next_vertex] = field[next_vertex], 4
    assert proper(rows, result, next_vertex)
    return result


def pullback(rows, field, hole, next_vertex, b, target):
    a = field[next_vertex]
    moved = exchange(rows, field, hole, next_vertex)
    old = components(rows, field, hole, (a, b))
    new = components(rows, moved, next_vertex, (a, b))
    assert all(not (part & target) or part <= target for part in new)
    root = next(part for part in old if next_vertex in part)
    bit = hole in target
    source = (target - {hole} - root) | (root if bit else set())
    assert hole not in source
    assert all(not (part & source) or part <= source for part in old)
    changed = switch(field, source, a, b)
    assert proper(rows, changed, hole)
    prepared = exchange(rows, changed, hole, next_vertex)
    correction = {x for x in root if x != next_vertex and ((x in target) != bit)}
    parts = components(rows, prepared, next_vertex, (a, b))
    assert all(not (part & correction) or part <= correction for part in parts)
    desired = switch(moved, target, a, b)
    actual = switch(prepared, correction, a, b)
    assert desired == actual and proper(rows, actual, next_vertex)
    count = sum(bool(part & correction) for part in parts)
    return count, dict(pair=[a, b], source=field, target_batch=sorted(target),
                      source_component=sorted(root), source_batch=sorted(source),
                      post_batch=changed, post_exchange=prepared,
                      correction=sorted(correction), final=actual)


def control(name, rows, field, hole, next_vertex):
    assert len(rows[next_vertex]) == 5 and proper(rows, field, hole)
    moved = exchange(rows, field, hole, next_vertex)
    checked, nonempty, first = 0, 0, None
    for b in range(4):
        if b == field[next_vertex]:
            continue
        parts = components(rows, moved, next_vertex, (field[next_vertex], b))
        for bits in product((False, True), repeat=len(parts)):
            target = set().union(*(part for bit, part in zip(bits, parts) if bit))
            count, witness = pullback(rows, field, hole, next_vertex, b, target)
            assert count <= 1
            checked += 1
            if count:
                nonempty += 1
                first = first or witness
    return dict(name=name, sphere=rotation(rows), old_hole=hole,
                new_hole=next_vertex, new_degree=5, batches_checked=checked,
                nonempty_single_corrections=nonempty, first_nonempty_witness=first)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    directory = Path(__file__).resolve().parents[3] / 'lean/fourcolor-classical/MettapediaFourColor'
    straight = vector((directory / 'FacialHoleExamples.lean').read_text(), 'straightStars')
    saved = (directory / 'HoleComponentSurgeryExample.lean').read_text()
    old, new = nested_vector(saved, 'oldValues'), nested_vector(saved, 'newValues')
    field = list(new[0])
    field[10] = 4
    controls = [control('straight-cap', straight, field, 10, 13)]
    fan = vector((directory / 'PartialWheelSourceObstruction.lean').read_text(), 'targetStars')
    hole, petal = 10, 9
    source = {x: set(ns) - {petal} for x, ns in enumerate(fan) if x != petal}
    for x in fan[petal]:
        if x != hole:
            source[hole].add(x)
            source[x].add(hole)
    colouring = extend({'adjacency': source}, {hole: 0})
    assert colouring is not None
    field = exchange(fan, [colouring.get(x, 4) for x in range(len(fan))], petal, hole)
    controls.append(control('fan-petal', fan, field, hole, petal))
    field = list(old[0])
    field[13] = 4
    moved = exchange(straight, field, 13, 10)
    target = next(part for part in components(straight, moved, 10, (0, 1)) if 13 in part)
    count, witness = pullback(straight, field, 13, 10, 1, target)
    assert count == 2
    assert sum(c['batches_checked'] for c in controls) == 26
    assert sum(c['nonempty_single_corrections'] for c in controls) == 10
    names = ['HoleBatchTransport', 'FiveStarBatchExamples', 'FiveStarBatchAudit']
    result = dict(status='EXACT_FACIAL_FIVE_BATCH_TRANSPORT_REPLAY', controls=controls,
                  pair_scope='Pairs containing the colour moved into the old hole.',
                  degree_six_negative_control=dict(correction_components=count, witness=witness),
                  all_source_batches_saturated=True, all_hole_moves_valid=True,
                  all_final_whole_fields_equal=True,
                  source_sha256={name: sha256((directory / (name + '.lean')).read_bytes()).hexdigest()
                                 for name in names},
                  scope='The uniform identity and five-star bound are Lean proofs. '
                        'These finite replays test physical batches in the same exteriors. '
                        'Uniform family finishing and additional certificate removal remain open.')
    text = json.dumps(result, indent=2) + '\n'
    if args.output:
        args.output.write_text(text)
    print(text, end='')


if __name__ == '__main__':
    main()
