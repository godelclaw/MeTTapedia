#!/usr/bin/env python3
"""Check native fan arms and repair on the original spherical rotations.

No auxiliary cone is read. The universal geometry and source repair are
Lean theorems; these fixed controls verify the existing native rows,
short arms, ordered boundary routing and complete reconstructed fields.
"""
from argparse import ArgumentParser
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import json

from audit_joint_component_update import rotation
from audit_winn_mixed_pair_repair import family
from audit_winn_end_mixed_repair import literal
from audit_winn_seven_source_repair import strategy
from bounded_fan_geometry import geometry, extend

if not __debug__:
    raise SystemExit('Run without optimization: assertions are audit checks.')

MODULES = ['FanSevenNativeSeparation', 'FanSevenNativeRepair',
           'FanSevenOriginalConsumers', 'FanSevenHatIndependence', 'FanSevenNativeAudit']


def native(source, j, fields):
    stars = family(source, 'nativeStars', j)
    exterior = family(source, 'exteriorStars', j)
    fan = geometry(7)
    outside = sorted(set(range(len(stars))) - set(fan['core']))
    H = {v: set(ns) for v, ns in enumerate(exterior)}
    assert exterior == [[outside.index(w) for w in stars[v] if w in outside] for v in outside]
    for v in range(len(stars)):
        ns = set(fan['adjacency'].get(v, ()))
        if v in outside:
            ns |= {outside[w] for w in H[outside.index(v)]}
        assert ns == set(stars[v])
    info = rotation(stars)
    assert info['euler'] == 2
    rim = [0, 1, 2, 9, 10, 11, 12]
    assert stars[8] == rim
    for omitted in range(3, 8):
        for q in range(8):
            if q == omitted:
                continue
            i = q if q < omitted else q-1
            assert rim[i] == q or q in stars[rim[i]]
            assert i < 3 or rim[i] in fan['core']
    for quad in combinations(range(8), 4):
        omitted = next(q for q in range(3, 8) if q not in quad)
        selected = [q if q < omitted else q-1 for q in quad]
        assert selected == sorted(set(selected))
    assert all(fields[v] != fields[w] for v in H for w in H[v])
    final, history, branch = strategy(H, fields)
    core = extend(fan, {v: final[v] for v in range(8)})
    assert core is not None
    whole = {outside[v]: c for v, c in final.items()}
    whole.update({v: core[v] for v in fan['core']})
    assert set(whole) == set(range(len(stars)))
    assert all(whole[v] != whole[w] for v, ns in enumerate(stars) for w in ns)
    assert all(whole[outside[v]] == final[v] for v in H)
    return dict(native=info, original_hub_star=rim, short_arms_checked=35,
                ordered_quadruples_checked=70, branch=branch,
                actual_exchanges=len(history), same_complete_exterior=True,
                complete_native_field_proper=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--kernel-report', type=Path)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    directory = Path(__file__).resolve().parents[3] / 'lean/fourcolor-classical/MettapediaFourColor'
    mixed = (directory / 'FanMixedPairNative.lean').read_text()
    middle = (directory / 'FanAllMiddleNative.lean').read_text()
    controls = [native(mixed, j, dict(enumerate(family(mixed, 'initialValue', j))))
                for j in range(3)]
    controls.append(native(mixed, 2, dict(enumerate(literal(middle, 'largeInitialValue')))))
    assert controls[2]['native']['minimum_degree'] == 5
    selected = [2, 4, 6]
    assert all({i, (i+1) % 7}.isdisjoint({j, (j+1) % 7})
               for i, j in combinations(selected, 2))
    result = dict(status='ORIGINAL_SPHERE_SUPPLIES_COMPLETE_FAN_SOURCE_REPAIR',
        source_sha256={m: sha256((directory/(m+'.lean')).read_bytes()).hexdigest() for m in MODULES},
        native_input_sha256={m: sha256((directory/(m+'.lean')).read_bytes()).hexdigest()
                             for m in ('FanMixedPairNative', 'FanAllMiddleNative')},
        theorem_scope='Every finite paired-fan source field, using its original spherical '
                      'rotation, injective ports, ordered seven-neighbour hub star and '
                      'boundary-cycle edges. At most six actual exchanges and whole-field '
                      'reconstruction. No auxiliary cone is required.',
        fixed_controls=controls, selected_hat_edges=selected,
        native_minimal_hat_guard='Birkhoff induced-five-cycle filling excludes edges '
                                 'between hats with disjoint rim endpoint pairs; '
                                 'the other three rim degrees need only be at least five.',
        auxiliary_cone_read=False, new_colouring_tables=False,
        new_original_certificate_removals=0,
        complete_assembly=dict(coverage_entries=633, original_certificates=533, rules=32),
        remaining='Actual planar smaller quotient, quotient-colouring source admission, '
                  'strict native dart descent, occurrence recognition and certificate consumer; '
                  'other degrees and one-six variants.')
    if args.kernel_report:
        report = json.loads(args.kernel_report.read_text())
        assert report['completed']
        assert [row['module'] for row in report['modules']] == ['MettapediaFourColor.'+m for m in MODULES]
        assert all(row['exit_code'] == 0 and row['source_sha256'] == result['source_sha256'][m]
                   for row, m in zip(report['modules'], MODULES))
        result['kernel'] = [{k: row[k] for k in ('module', 'source_sha256', 'olean_sha256',
                           'olean_bytes', 'frontend_wall_seconds')} for row in report['modules']]
    text = json.dumps(result, indent=2)+'\n'
    if args.output:
        args.output.write_text(text)
    print(text, end='')


if __name__ == '__main__':
    main()
