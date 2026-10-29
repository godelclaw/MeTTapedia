#!/usr/bin/env python3
"""Replay the two correction branches on the existing physical strip sphere."""
from pathlib import Path
from hashlib import sha256
import argparse
import json

from audit_joint_component_update import vector, rotation
from audit_strip_core_colours import vector as nested_vector


if not __debug__:
    raise SystemExit('Run without optimization: assertions are audit checks.')


def components(rows, values, hole, pair):
    active = {v for v, c in enumerate(values) if v != hole and c in pair}
    result = []
    while active:
        root = min(active)
        seen, todo = {root}, [root]
        active.remove(root)
        while todo:
            for v in rows[todo.pop()]:
                if v in active:
                    active.remove(v)
                    seen.add(v)
                    todo.append(v)
        result.append(seen)
    return result


def proper(rows, values, hole):
    return all(values[u] != values[v] for u, ns in enumerate(rows)
               for v in ns if u != hole and v != hole)


def switch(rows, before, after, hole, vertices):
    assert vertices in components(rows, before, hole, (0, 1))
    actual = [1 - c if v in vertices else c for v, c in enumerate(before)]
    assert all(actual[v] == after[v] for v in range(len(rows)) if v != hole)
    assert proper(rows, after, hole)


def exchange(rows, before, after):
    assert sum(before[v] == before[10] for v in rows[13]) == 1
    assert after[13] == before[10]
    assert all(before[v] == after[v] for v in range(len(rows)) if v not in (10, 13))
    assert proper(rows, after, 10)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    directory = Path(__file__).resolve().parents[3] / 'lean/fourcolor-classical/MettapediaFourColor'
    source = (directory / 'HoleComponentSurgeryExample.lean').read_text()
    rows = vector((directory / 'FacialHoleExamples.lean').read_text(), 'straightStars')
    sphere = rotation(rows)
    old, new = nested_vector(source, 'oldValues'), nested_vector(source, 'newValues')
    assert len(old) == 3 and len(new) == 4
    assert all(proper(rows, values, 13) for values in old)
    assert all(proper(rows, values, 10) for values in new)
    switch(rows, old[0], old[1], 13, {0, 2, 6, 7, 10, 11})
    switch(rows, old[1], old[2], 13, {4})
    exchange(rows, old[0], new[0])
    exchange(rows, old[2], new[1])
    switch(rows, new[0], new[3], 10, {4, 13})
    switch(rows, new[1], new[2], 10, {0, 6, 7, 11})
    switch(rows, new[2], new[3], 10, {2})
    residual = {v for v in range(len(rows)) if v != 10 and new[1][v] != new[3][v]}
    assert residual == {0, 2, 6, 7, 11}
    assert all(K & set(rows[13]) for K in [{0, 2, 6, 7, 10, 11}, {4}])
    assert all(K & set(rows[10]) for K in [{0, 6, 7, 11}, {2}, {4, 13}])
    assert residual not in components(rows, new[1], 10, (0, 1))
    assert [len(rows[v]) for v in (9, 10, 11, 12, 13)] == [5, 6, 6, 6, 5]
    result = dict(status='EXACT_PHYSICAL_TWO_CORRECTION_REPLAY', sphere=sphere,
                  old_hole=13, new_hole=10, pair=[0, 1],
                  actual_component_switches_checked=5, actual_hole_exchanges_checked=2,
                  old_rooted_batch=[[0, 2, 6, 7, 10, 11], [4]],
                  correction_components=[[0, 6, 7, 11], [2]],
                  target_component=[4, 13], one_same_pair_correction_impossible=True,
                  original_certificates_removed=0, uniform_finishing_claimed=False,
                  source_sha256={name: sha256((directory / (name + '.lean')).read_bytes()).hexdigest()
                                 for name in ['HoleComponentSurgeryExample', 'HoleComponentSurgeryAudit']},
                  scope='One exact surgery rule on an existing physical strip sphere. Does not exclude other colour pairs, factorizations or strip finishing; its low-degree exterior is not a minimal-counterexample obstruction.')
    text = json.dumps(result, indent=2) + '\n'
    if args.output:
        args.output.write_text(text)
    print(text, end='')


if __name__ == '__main__':
    main()
