#!/usr/bin/env python3
"""Replay native consumers of the arbitrary-width end-mixed fan repair.

The universal statement is a Lean theorem. This independent replay checks
the two displayed widths, their actual rotations and components, and the
complete shared exterior retained by reconstruction.
"""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import ast
import json
import re

from audit_joint_component_update import rotation
from audit_winn_mixed_pair_repair import adaptive, consumer
from bounded_fan_geometry import geometry, extend

if not __debug__:
    raise SystemExit('Run without optimization: assertions are audit checks.')


def literal(source, name):
    body = source.split('def ' + name + ' :', 1)[1].split(':=', 1)[1]
    body = re.split(r'\n(?=def |instance |theorem |private )', body, 1)[0].strip()
    body = re.sub(r'\bc([0-3])\b', r'\1', body.lstrip('!'))
    return ast.literal_eval(body)


def nine(source):
    stars = literal(source, 'nativeStars')
    exterior = literal(source, 'exteriorStars')
    cone = literal(source, 'coneStars')
    initial = dict(enumerate(literal(source, 'initialValue')))
    fan = geometry(9)
    H = {v: set(ns) for v, ns in enumerate(exterior)}
    assert len(stars) == 17 and len(H) == 10 and len(cone) == 11
    assert list(initial.values()) == [2,1,2,0,1,0,3,0,3,0]
    assert all(initial[u] != initial[v] for u in H for v in H[u])
    assert set(fan['core']) == set(range(10, 17))
    for v in range(17):
        assert set(stars[v]) == set(fan['adjacency'][v]) | (H[v] if v < 10 else set())
    assert cone[10] == list(range(10))
    for v in H:
        assert set(cone[v]) == H[v] | {10}
    native_info, cone_info = rotation(stars), rotation(cone)
    assert native_info['euler'] == cone_info['euler'] == 2
    assert len(stars[10]) == 9 and all(len(stars[v]) == 5 for v in range(11, 17))
    assert extend(fan, initial) is None
    final, history = adaptive(H, initial)
    reconstructed = extend(fan, final)
    assert reconstructed is not None
    whole = dict(final)
    whole.update({v: reconstructed[v] for v in fan['core']})
    assert set(whole) == set(range(17))
    assert all(whole[u] != whole[v] for u, ns in enumerate(stars) for v in ns)
    assert all(whole[v] == final[v] for v in H)
    return dict(hub_degree=9, native=native_info, cone=cone_info,
                initial_direct_extension=False, physical_history=history,
                history_length=len(history), final_whole_field_proper=True,
                same_complete_exterior=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--kernel-report', type=Path)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    repo = Path(__file__).resolve().parents[3]
    directory = repo / 'lean/fourcolor-classical/MettapediaFourColor'
    modules = ['FanEndMixedRepair', 'FanEndMixedNative', 'FanEndMixedAudit']
    source = (directory / 'FanEndMixedNative.lean').read_text()
    base = consumer((directory / 'FanMixedPairNative.lean').read_text(), 2)
    base['hub_degree'] = 7
    result = dict(
        status='ARBITRARY_WIDTH_END_MIXED_REPAIR_WITH_NATIVE_CONSUMERS',
        source_sha256={m: sha256((directory / (m+'.lean')).read_bytes()).hexdigest()
                       for m in modules},
        theorem_scope='Every number of pairs at least two; first free port colour one, '
                      'all later free ports colour three, hats zero, end colours two, '
                      'and the middle hub neighbour colour one. An actual spherical collar supplies '
                      'at most three current-component exchanges and reconstruction retaining '
                      'the complete final exterior.',
        consumers=[base, nine(source)],
        remaining='Other binary source words, even degrees and one-six variants; '
                  'generic native quotient admissibility, strict dart descent and full fan oracle.',
        new_original_certificate_removals=0,
        complete_assembly=dict(coverage_entries=633, original_certificates=533, rules=32))
    if args.kernel_report:
        report = json.loads(args.kernel_report.read_text())
        assert report['completed']
        assert [x['module'] for x in report['modules']] == ['MettapediaFourColor.'+m for m in modules]
        assert all(x['exit_code'] == 0 and x['source_sha256'] == result['source_sha256'][m]
                   for x, m in zip(report['modules'], modules))
        result['kernel'] = [{key: x[key] for key in ('module', 'source_sha256', 'olean_sha256',
                            'olean_bytes', 'frontend_wall_seconds')} for x in report['modules']]
    text = json.dumps(result, indent=2)+'\n'
    if args.output:
        args.output.write_text(text)
    print(text, end='')


if __name__ == '__main__':
    main()
