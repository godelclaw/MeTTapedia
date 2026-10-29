#!/usr/bin/env python3
"""Replay the one-switch constant-fourth strategy on two native fan sources.

Both reconstruction branches use explicit formulas, without colouring
search. Universal width and physical-history correctness are Lean results;
these checks validate the displayed native inputs and their whole fields.
"""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import json

from audit_joint_component_update import rotation
from audit_winn_end_mixed_repair import literal
from bounded_fan_geometry import geometry

if not __debug__:
    raise SystemExit('Run without optimization: assertions are audit checks.')


def consumer(old_source, cone_source, namespace, pairs):
    old = old_source.split('namespace '+namespace, 1)[1].split('end '+namespace, 1)[0]
    new = cone_source.split('namespace '+namespace, 1)[1].split('end '+namespace, 1)[0]
    stars = literal(old, 'stars')
    exterior = literal(old, 'exteriorStars')
    cone = literal(new, 'coneStars')
    fan, N = geometry(2*pairs+3), 2*pairs+4
    outside = sorted(set(range(len(stars))) - set(fan['core']))
    # Verify the actual published source function before interpreting it.
    body = old.split('def initialValue', 1)[1].split(':=', 1)[1].split('\ndef ', 1)[0]
    expected = ('if v.val = 0 ∨ v.val = 2 then c2 else if v.val = 1 then c1 '
                f'else if v.val < {N} then (if v.val % 2 = 1 then c0 else c3) else c2')
    assert ''.join(body.split()) == ''.join(expected.split())
    initial = {v: 2 if v in (0, 2) or v >= N else 1 if v == 1 else 0 if v % 2 else 3
               for v in outside}
    H = {v: set(stars[v]) & set(outside) for v in outside}
    assert exterior == [[outside.index(w) for w in stars[v] if w in outside] for v in outside]
    assert all(initial[u] != initial[v] for u in H for v in H[u])
    centre = len(outside)
    assert cone[centre] == list(range(N)) and len(cone) == centre+1
    for i, v in enumerate(outside):
        assert set(cone[i]) == {outside.index(w) for w in H[v]} | ({centre} if i < N else set())
    native_info, cone_info = rotation(stars), rotation(cone)
    assert native_info['euler'] == cone_info['euler'] == 2
    assert len(stars[N]) == 2*pairs+3
    assert all(len(stars[v]) == 5 for v in fan['core'] if v != N)

    def component(pair, root):
        assert initial[root] in pair
        seen, todo = {root}, [root]
        while todo:
            for v in H[todo.pop()] - seen:
                if initial[v] in pair:
                    seen.add(v)
                    todo.append(v)
        return seen

    hats = [2*i+3 for i in range(pairs+1)]
    first = component((0, 1), 3)
    all_hats = all(v in first for v in hats)
    pair, root = ((2, 3), 4) if all_hats else ((0, 1), 3)
    selected = component(pair, root)
    final = {v: initial[v] ^ pair[0] ^ pair[1] if v in selected else initial[v] for v in H}
    assert all(final[u] != final[v] for u in H for v in H[u])
    if all_hats:
        assert final[0] == final[2] == final[4] == 2
        assert all(final[v] == 0 for v in hats)
        assert all(final[2*i+4] in (2, 3) for i in range(pairs))
        # A reset at the first free port fixes every right petal at one.
        core = {N: 0}
        for i in range(pairs):
            core[N+1+2*i] = 3 if final[2*i+4] == 2 else 2
            core[N+2+2*i] = 1
        transition = None
    else:
        values = [final[v] for v in hats]
        assert set(values) == {0, 1}
        transition = next(i for i in range(pairs) if values[i] != values[i+1])
        opposite = lambda c: 1 if c == 0 else 0
        core = {N: 3}
        for i in range(pairs):
            core[N+1+2*i] = opposite(values[i]) if i <= transition else 2
            core[N+2+2*i] = 2 if i < transition else opposite(values[i+1])
    whole = dict(final)
    whole.update(core)
    assert set(whole) == set(range(len(stars)))
    assert all(whole[u] != whole[v] for u, ns in enumerate(stars) for v in ns)
    assert all(whole[v] == final[v] for v in H)
    return dict(pairs=pairs, native=native_info, cone=cone_info,
                source_complete_field=initial, all_hats_in_first_component=all_hats,
                first_component=sorted(first), chosen_pair=pair, chosen_root=root,
                switched_component=sorted(selected), physical_steps=1,
                final_complete_exterior=final, adjacent_hat_change=transition,
                core=core, complete_native_field_proper=True, same_complete_exterior=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--kernel-report', type=Path)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    repo = Path(__file__).resolve().parents[3]
    directory = repo / 'lean/fourcolor-classical/MettapediaFourColor'
    modules = ['FanHatTransitionRepair', 'FanConstantFourthRepair',
               'FanConstantFourthNative', 'FanConstantFourthAudit']
    old = (directory / 'FanReconstructionNative.lean').read_text()
    new = (directory / 'FanConstantFourthNative.lean').read_text()
    controls = [consumer(old, new, 'Nine', 3), consumer(old, new, 'Eleven', 4)]
    assert [x['all_hats_in_first_component'] for x in controls] == [True, False]
    result = dict(status='UNBOUNDED_ONE_SWITCH_CONSTANT_FOURTH_REPAIR',
        source_sha256={m: sha256((directory/(m+'.lean')).read_bytes()).hexdigest() for m in modules},
        native_input_sha256=sha256(old.encode()).hexdigest(),
        theorem_scope='Every positive number of petal pairs; ends colour two, middle '
                      'neighbour one, hats zero and all free ports three. An actual '
                      'spherical collar supplies exactly one physical switch and complete '
                      'reconstruction retaining the entire final exterior.',
        native_cone_fixtures=2, consumers=controls, colouring_search_used=False,
        new_original_certificate_removals=0,
        complete_assembly=dict(coverage_entries=633, original_certificates=533, rules=32),
        remaining='Other source coverage at higher widths, palette/reflection assembly, '
                  'even-degree and one-six variants, generic native planar quotient, '
                  'strict dart descent and full fan oracle.')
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
