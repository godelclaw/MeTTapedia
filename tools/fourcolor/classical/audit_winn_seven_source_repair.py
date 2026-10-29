#!/usr/bin/env python3
"""Replay whole-field normalization, reflection and native fan reconstruction.

The universal source-coverage and exact history-transport laws are Lean
theorems. These fixed geometric controls independently check actual full
components, colour renaming, reflected port labels and final native fields.
Small core reconstruction search is used only in these program controls.
"""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import json

from audit_joint_component_update import rotation
from audit_winn_end_mixed_repair import literal
from audit_winn_mixed_pair_repair import family, adaptive
from audit_winn_all_middle_repair import adaptive_all_middle
from bounded_fan_geometry import geometry, extend

if not __debug__:
    raise SystemExit('Run without optimization: assertions are audit checks.')

REFLECT = [2, 1, 0, 7, 6, 5, 4, 3]
MODULES = ['KempeBoundaryOrder', 'KempePaletteTransport', 'FanMixedPairRepair',
           'FanReflectedMixedRepair', 'FanSevenSourceRepair',
           'FanSevenSourceNative', 'FanSevenSourceAudit']


def component(H, C, pair, root):
    assert C[root] in pair
    seen, todo = {root}, [root]
    while todo:
        for v in H[todo.pop()] - seen:
            if C[v] in pair:
                seen.add(v)
                todo.append(v)
    return seen


def strategy(H, C):
    assert all(C[v] == C[3] for v in (3, 5, 7))
    assert all(C[v] != C[3] for v in (0, 1, 2, 4, 6))
    if C[0] != C[2] or C[0] in (C[4], C[6]):
        return dict(C), [], 'direct'
    u, b, a = C[3], C[1], C[0]
    assert len({u, b, a}) == 3
    fourth = ({0, 1, 2, 3} - {u, b, a}).pop()
    forward, back = {u: 0, b: 1, a: 2, fourth: 3}, [u, b, a, fourth]
    normalized = {v: forward[c] for v, c in C.items()}
    source = (normalized[4], normalized[6])
    reflection = source == (3, 1)
    rename = lambda v: REFLECT[v] if reflection and v < 8 else v
    J = {rename(v): {rename(w) for w in ns} for v, ns in H.items()}
    E = {rename(v): c for v, c in normalized.items()}
    if source == (1, 1):
        result = adaptive_all_middle(J, E)
        final, path = result['final_complete_exterior'], result['history']
    elif source in ((1, 3), (3, 1)):
        final, path = adaptive(J, E)
    else:
        assert source == (3, 3)
        first = component(J, E, (0, 1), 3)
        pair, root = ((2, 3), 4) if {3, 5, 7} <= first else ((0, 1), 3)
        K = component(J, E, pair, root)
        final = {v: c ^ pair[0] ^ pair[1] if v in K else c for v, c in E.items()}
        path = [dict(pair=pair, root=root, component=sorted(K))]
    current, physical = dict(C), []
    for command in path:
        pair = tuple(back[c] for c in command['pair'])
        root = rename(command['root'])
        predicted = {rename(v) for v in command.get('component', command.get('actual_component'))}
        actual = component(H, current, pair, root)
        assert actual == predicted
        current = {v: c ^ pair[0] ^ pair[1] if v in actual else c for v, c in current.items()}
        assert all(current[v] != current[w] for v in H for w in H[v])
        physical.append(dict(pair=pair, root=root, actual_component=sorted(actual)))
    assert current == {v: back[final[rename(v)]] for v in H}
    assert len(physical) <= 6
    return current, physical, str(source)


def control(stars, exterior, cone, initial, label):
    fan = geometry(7)
    outside = sorted(set(range(len(stars))) - set(fan['core']))
    H = {v: set(ns) for v, ns in enumerate(exterior)}
    assert set(initial) == set(H)
    assert exterior == [[outside.index(w) for w in stars[v] if w in outside] for v in outside]
    assert all(initial[v] != initial[w] for v in H for w in H[v])
    assert rotation(stars)['euler'] == rotation(cone)['euler'] == 2
    final, history, branch = strategy(H, initial)
    rebuilt = extend(fan, {v: final[v] for v in range(8)})
    assert rebuilt is not None
    whole = {outside[v]: c for v, c in final.items()}
    whole.update({v: rebuilt[v] for v in fan['core']})
    assert set(whole) == set(range(len(stars)))
    assert all(whole[v] != whole[w] for v, ns in enumerate(stars) for w in ns)
    assert all(whole[outside[v]] == final[v] for v in H)
    return dict(label=label, native=rotation(stars), branch=branch,
                physical_history=history, physical_steps=len(history),
                same_complete_exterior=True, complete_native_field_proper=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--kernel-report', type=Path)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    repo = Path(__file__).resolve().parents[3]
    directory = repo / 'lean/fourcolor-classical/MettapediaFourColor'
    mixed = (directory / 'FanMixedPairNative.lean').read_text()
    middle = (directory / 'FanAllMiddleNative.lean').read_text()
    controls = []
    for j in range(3):
        stars, ext, cone, values = [family(mixed, key, j) for key in
                                   ('nativeStars', 'exteriorStars', 'coneStars', 'initialValue')]
        C = dict(enumerate(values))
        controls.append(control(stars, ext, cone, C, f'mixed-{j}'))
        if j == 2:
            palette = [2, 0, 3, 1]
            controls.append(control(stars, ext, cone, {v: palette[c] for v, c in C.items()},
                                    'same-whole-field-renamed'))
    controls.append(control(literal(middle, 'nativeStars'), literal(middle, 'exteriorStars'),
                            literal(middle, 'coneStars'),
                            dict(enumerate(literal(middle, 'initialValue'))), 'pole-all-middle'))
    controls.append(control(family(mixed, 'nativeStars', 2), family(mixed, 'exteriorStars', 2),
                            family(mixed, 'coneStars', 2),
                            dict(enumerate(literal(middle, 'largeInitialValue'))),
                            'minimum-five-all-middle'))
    # Relabel one existing complete source; reverse the four-petal path.
    stars, ext, cone, C = [family(mixed, key, 0) for key in
                           ('nativeStars', 'exteriorStars', 'coneStars', 'initialValue')]
    r = lambda v: REFLECT[v] if v < 8 else 21-v if 9 <= v <= 12 else v
    rename_rows = lambda rows: [[r(w) for w in rows[r(v)]] for v in range(len(rows))]
    controls.append(control(rename_rows(stars), [[REFLECT[w] for w in ext[REFLECT[v]]]
                                                for v in range(8)], rename_rows(cone),
                            {REFLECT[v]: c for v, c in enumerate(C)}, 'same-geometry-reflected'))
    assert controls[-1]['branch'] == '(3, 1)'
    result = dict(status='COMPLETE_DEGREE_SEVEN_SOURCE_REPAIR',
        source_sha256={m: sha256((directory/(m+'.lean')).read_bytes()).hexdigest() for m in MODULES},
        native_input_sha256={m: sha256((directory/(m+'.lean')).read_bytes()).hexdigest()
                             for m in ('FanMixedPairNative', 'FanAllMiddleNative')},
        theorem_scope='Every whole degree-seven source field with monochromatic hats, '
                      'other ports different from the hat colour, spherical collar and '
                      'boundary-cycle edges; at most six actual switches and reconstruction '
                      'retaining the entire final exterior.',
        fixed_controls=controls, new_source_census=False,
        core_reconstruction_search='Only for the fixed program controls; not a Lean proof dependency.',
        new_original_certificate_removals=0,
        complete_assembly=dict(coverage_entries=633, original_certificates=533, rules=32),
        remaining='Generic native planar source quotient, strict dart descent and actual '
                  'certificate consumer; higher-degree and one-six source coverage.')
    if args.kernel_report:
        report = json.loads(args.kernel_report.read_text())
        assert report['completed']
        assert [m['module'] for m in report['modules']] == ['MettapediaFourColor.'+m for m in MODULES]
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
