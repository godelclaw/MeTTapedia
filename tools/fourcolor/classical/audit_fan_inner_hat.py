#!/usr/bin/env python3
"""Replay the two displayed native consumers of the shared inner-hat phase.

The generic repair is a Lean theorem. This independent replay checks complete
ordinary spherical graphs, common actual exterior components, elementary
switches, and one reconstructed whole colouring. It asserts no universal
source supply, new oracle, certificate removal, or minimal-counterexample host.
"""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import json
import re

from audit_joint_component_update import rotation, vector
from audit_winn_end_mixed_repair import literal
from audit_winn_seven_source_repair import component
from bounded_fan_geometry import geometry

if not __debug__:
    raise SystemExit('Run without optimization: assertions validate the replay.')

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
DIRECTORY = REPO/'lean/fourcolor-classical/MettapediaFourColor'
MODULES = ['FanInnerHatRepair', 'FanInnerHatNative', 'FanInnerHatAudit']


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def control(source, name, r):
    block = source.split('namespace '+name,1)[1].split('end '+name,1)[0]
    stars, exterior, cone = (literal(block,label+'Stars')
                             for label in ('native','exterior','cone'))
    C = dict(enumerate(vector(block,'value')))
    m, N = r+2, 2*r+8
    g = geometry(2*m+3)
    outside = list(range(N))+[4*m+5,4*m+6]
    assert len(stars) == 4*m+7 and len(exterior) == N+2
    assert len(cone) == N+3 and set(C) == set(range(N+2))
    native_info, cone_info = rotation(stars), rotation(cone)
    H = {i:set(ns) for i,ns in enumerate(exterior)}
    assert all(C[u] != C[v] for u in H for v in H[u])
    assert exterior == [sorted(outside.index(v) for v in stars[u] if v in outside)
                        for u in outside]
    for u in range(len(stars)):
        expected = set(g['adjacency'].get(u,()))
        if u in outside:
            expected |= {outside[j] for j in H[outside.index(u)]}
        assert set(stars[u]) == expected
    assert len(stars[N]) == 2*m+3
    assert all(len(stars[v]) == 5 for v in g['petals'])
    residual = [len(stars[v]) for v in range(3)]
    assert min(residual) >= 5
    assert cone[N+2] == list(range(N))
    for v in H:
        assert set(cone[v]) == H[v] | ({N+2} if v < N else set())
    assert [C[v] for v in range(7)] == [2,1,2,0,2,3,1]
    assert all(C[2*j+3] == 2 for j in range(2,m)) and C[N-1] == 3
    assert all(C[2*j+4] == 1 for j in range(1,m))
    common = component(H,C,(0,1),6)
    assert {2*j+4 for j in range(1,m)} <= common
    # Nonextension is proved generically in Lean: the two adjacent petals
    # around hat two are each forced to the same remaining colour.
    assert C[7] == 2 and C[6] == C[8] == 1
    D = dict(C)
    history = []
    for j in range(2,m):
        root = 2*j+3
        selected = component(H,D,(2,3),root)
        assert selected == {root}
        D = {v:c^1 if v in selected else c for v,c in D.items()}
        assert all(D[u] != D[v] for u in H for v in H[u])
        history.append(dict(pair=[2,3],root=root,component=sorted(selected)))
    assert len(history) == r
    whole = {outside[v]:c for v,c in D.items()} | {N:3}
    for j in range(m):
        whole[N+1+2*j] = 1 if j == 0 else 2
        whole[N+2+2*j] = 0
    assert set(whole) == set(range(len(stars)))
    assert all(whole[u] != whole[v] for u,ns in enumerate(stars) for v in ns)
    assert all(whole[outside[v]] == D[v] for v in H)
    return dict(label=name,extra_tail_pairs=r,hub_degree=2*m+3,
        native=native_info,collar=cone_info,three_remaining_rim_degrees=residual,
        prescribed_petal_degrees=[5]*(2*m),complete_incoming_exterior=list(C.values()),
        common_zero_one_component=sorted(common),physical_history=history,
        elementary_switches=len(history),complete_final_exterior=list(D.values()),
        complete_native_field=[whole[v] for v in range(len(stars))],
        same_complete_final_exterior=True,all_native_edges_proper=True,
        domain='Ordinary spherical occurrence; no minimal-counterexample host is claimed.')


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--kernel-report',type=Path,required=True)
    parser.add_argument('--output',type=Path)
    args = parser.parse_args()
    report = json.loads(args.kernel_report.read_text())
    assert report['completed'] and not report['native_code_generation']
    assert report['reference_revision'] == '3db71e0a786a1f19be04c5266fe3d06fed216885'
    assert [row['module'] for row in report['modules']] == ['MettapediaFourColor.'+m for m in MODULES]
    library = DIRECTORY.parent/'.lake/build/lib/lean'
    def check_artifacts(rows):
        for row in rows:
            name = row['module'].split('.')[-1]
            assert digest(DIRECTORY/(name+'.lean')) == row['source_sha256'],name
            assert digest(library/'MettapediaFourColor'/(name+'.olean')) == row['olean_sha256'],name
        return len(rows)
    assert all(row['exit_code'] == 0 for row in report['modules'])
    check_artifacts(report['modules'])
    prior = json.loads((HERE/'native-fan7-assembly-measurements.json').read_text())
    skeleton = json.loads((HERE/'skeleton-degree-assembly-measurements.json').read_text())
    model = json.loads((HERE/'winn-native-fan-model-measurements.json').read_text())
    tail = json.loads((HERE/'fan-tail-reset-measurements.json').read_text())
    preserved = (check_artifacts(prior['modules'])+check_artifacts(skeleton['modules'])+
                 check_artifacts(model['kernel'])+check_artifacts(tail['modules']))
    log = (args.kernel_report.parent/'FanInnerHatAudit.log').read_text()
    match = re.search(r'Fan inner hats: (\d+) generic roots, (\d+) native roots;\s*(\d+) declarations;',log)
    assert match and match.group(1,2) == ('6','12')
    source = (DIRECTORY/'FanInnerHatNative.lean').read_text()
    result = dict(status='SHARED_UNBOUNDED_INNER_HAT_BRANCH_WITH_PHYSICAL_CONSUMERS',
        modules=report['modules'],native_code_generation=False,
        audit=dict(generic_roots=6,native_roots=12,declarations=int(match[3]),
                   allowed_axioms=['propext','Classical.choice','Quot.sound']),
        theorem_scope='Any number r of extra tail pairs; one whole current exterior '
            'with prefix two,one,two,zero,two,three,one, binary two/three tail hats '
            'ending three, free tail ports one, ordered complementary separation, '
            'and an actual zero/one component containing every nonfirst free port. '
            'A common phase changes exactly the colour-two inner hats to three. '
            'The full paired fan is reconstructed with the same final exterior. '
            'When r is positive and the first inner hat is two, direct extension is impossible.',
        interface_ports='2*r+8; unbounded and retained jointly',
        fixed_native_consumers=[control(source,'Nine',1),control(source,'Eleven',2)],
        original_complete_assembly_preserved=dict(coverage_entries=633,
            original_certificates=532,rules=32,matched_artifact_pairs=preserved),
        new_original_certificate_removals=0,new_colouring_tables=False,
        source_census=False,kernel_seconds_saved_credited=0,
        remaining='The common component is an observed source branch. Full '
            'higher-hub source selection, even hub degrees, one-six variants, '
            'native higher-hub smaller-map admission and strict dart descent, '
            'and compact universal coverage remain open. No oracle or removal is credited.')
    text = json.dumps(result,indent=2)+'\n'
    if args.output:
        args.output.write_text(text)
    print(text,end='')


if __name__ == '__main__':
    main()
