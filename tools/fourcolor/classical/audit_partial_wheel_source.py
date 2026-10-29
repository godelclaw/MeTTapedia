#!/usr/bin/env python3
"""Replay the native geometry of a partial-wheel quotient obstruction.

The universal source-colouring assertion is a symbolic Lean theorem.
This independent check reconstructs the quotient, checks both spherical
rotations and replays its two elementary four-colour constraints.
"""
from hashlib import sha256
from itertools import product
from pathlib import Path
import argparse
import json

from audit_joint_component_update import rotation, vector
from bounded_fan_geometry import extend


if not __debug__:
    raise SystemExit('Run without optimization: assertions are audit checks.')


def edges(rows):
    return {tuple(sorted((u, v))) for u, ns in enumerate(rows) for v in ns}


def connected(rows, vertices):
    vertices = set(vertices)
    assert vertices
    seen, todo = {min(vertices)}, [min(vertices)]
    while todo:
        for v in rows[todo.pop()]:
            if v in vertices and v not in seen:
                seen.add(v)
                todo.append(v)
    return seen == vertices


def proper(rows, values):
    return (len(rows) == len(values) and set(values) <= set(range(4))
            and all(values[u] != values[v] for u, v in edges(rows)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    directory = Path(__file__).resolve().parents[3] / 'lean/fourcolor-classical/MettapediaFourColor'
    names = ['PartialWheelSourceObstruction', 'PartialWheelSourceAudit']
    source = (directory / (names[0] + '.lean')).read_text()
    target, smaller = vector(source, 'targetStars'), vector(source, 'sourceStars')
    quotient, image = vector(source, 'quotientStars'), vector(source, 'image')
    source_values, target_values = vector(source, 'sourceValues'), vector(source, 'targetValues')
    target_sphere, source_sphere = rotation(target), rotation(smaller)
    core, hats = set(range(8, 13)), {0, 2, 4, 6}
    assert len(target) == 16 and len(smaller) == 8
    assert set(image) == set(range(8))
    assert {v for v, i in enumerate(image) if i == 0} == core | hats
    assert all(connected(target, [v for v, i in enumerate(image) if i == j])
               for j in range(8))
    assert all(sum(i == j for i in image) == 1 for j in range(1, 8))
    assert all(v not in target[u] for u in hats for v in hats)
    mapped = {tuple(sorted((image[u], image[v]))) for u, v in edges(target)
              if image[u] != image[v]}
    assert mapped == edges(quotient)
    assert edges(quotient) <= edges(smaller)
    assert edges(smaller) - edges(quotient) == {(2, 5), (4, 5)}
    assert source_sphere['darts'] < target_sphere['darts']
    assert target[8] == [0, 1, 2, 9, 10, 11, 12]
    assert [len(target[v]) for v in range(8, 13)] == [7, 5, 5, 5, 5]
    assert [len(target[v]) for v in (0, 1, 2)] == [5, 8, 6]
    assert proper(smaller, source_values) and proper(quotient, source_values)
    assert proper(target, target_values)

    # Both ports are neighbours of the same triangle in the exact quotient.
    assert {(0, 5), (0, 6), (5, 6), (0, 1), (1, 5), (1, 6),
            (0, 3), (3, 5), (3, 6)} <= edges(quotient)
    # The corresponding triangle inside the fan forces hub 8 equal to
    # port 5 when hats 0,4,6 are equal. Hub 8 is adjacent to port 1.
    assert {(8, 10), (8, 11), (0, 8), (1, 8), (10, 11), (4, 10),
            (6, 11), (5, 10), (5, 11), (4, 5)} <= edges(target)
    checked = 0
    for a, b, c, x, y in product(range(4), repeat=5):
        if len({a, b, c}) == 3 and x not in (a, b, c) and y not in (a, b, c):
            assert x == y
            checked += 1
    assert checked == 24

    fixed = {v: source_values[image[v]] for v in range(16) if v not in core}
    assert source_values[1] == source_values[3]
    assert extend({'adjacency': dict(enumerate(target))}, fixed) is None
    result = dict(
        status='EXACT_PARTIAL_WHEEL_QUOTIENT_REPLAY', target_sphere=target_sphere,
        smaller_sphere=source_sphere, core=sorted(core), hats=sorted(hats),
        prescribed_degrees=[7, 5, 5, 5, 5], remaining_rim_degrees=[5, 8, 6],
        exact_quotient=True, all_fibres_connected=True, hats_independent=True,
        planar_source_added_edges=[[2, 5], [4, 5]],
        source_and_target_colour_witnesses=True,
        four_colour_gadget_assignments_checked=checked,
        retained_witness_has_no_core_extension=True,
        universal_no_reconstruction='Symbolic Lean proof; no full-colouring census used.',
        source_sha256={name: sha256((directory / (name + '.lean')).read_bytes()).hexdigest()
                       for name in names},
        scope='This exact connected quotient cannot preserve its imposed hat equality '
              'during fan reconstruction. Neither fan repair with exterior recolouring '
              'nor a different quotient is refuted. The exterior has minimum degree three '
              'and is not a minimal-counterexample obstruction.')
    text = json.dumps(result, indent=2) + '\n'
    if args.output:
        args.output.write_text(text)
    print(text, end='')


if __name__ == '__main__':
    main()
