#!/usr/bin/env python3
"""Replay actual fan-tail histories and the shared reconstruction audit.

Only the two displayed native geometries are read. Each control retains
its complete exterior field through five actual component exchanges.
The universal tail branch is a Lean theorem; this program does not assert
that every higher fan source reaches that branch.
"""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import json
import re

from audit_joint_component_update import rotation
from audit_winn_end_mixed_repair import literal
from audit_winn_seven_source_repair import component
from bounded_fan_geometry import geometry

if not __debug__:
    raise SystemExit('Run without optimization: assertions validate the replay.')

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
DIRECTORY = REPO/'lean/fourcolor-classical/MettapediaFourColor'
MODULES = ['FanTailResetReconstruction', 'FanTailResetRepair',
           'FanTailResetNative', 'FanTailResetAudit']


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def control(source, name, r):
    block = source.split('namespace '+name,1)[1].split('end '+name,1)[0]
    stars = literal(block,'nativeStars')
    exterior = literal(block,'exteriorStars')
    cone = literal(block,'coneStars')
    m, N = r+2, 2*(r+2)+4
    w = 4*m+5
    assert len(stars) == w+2 and len(exterior) == N+2 and len(cone) == N+3
    native_info, cone_info = rotation(stars), rotation(cone)
    g = geometry(2*m+3)
    outside = list(range(N))+[w,w+1]
    H = {i: set(ns) for i,ns in enumerate(exterior)}
    assert exterior == [[outside.index(v) for v in stars[u] if v in outside] for u in outside]
    assert len(stars[N]) == 2*m+3 and all(len(stars[v]) == 5 for v in g['petals'])
    assert all(len(stars[v]) >= 5 for v in range(3))
    for v in range(len(stars)):
        expected = set(g['adjacency'].get(v,()))
        if v in outside:
            expected |= {outside[j] for j in H[outside.index(v)]}
        assert set(stars[v]) == expected
    assert cone[N+2] == list(range(N))
    for v in H:
        assert set(cone[v]) == H[v] | ({N+2} if v < N else set())
    body = block.split('def value (s : Fin 5)',1)[1].split(':=',1)[1].split('\ndef field',1)[0]
    expected = f'''if v.val = {N+1} then (if 2 ≤ s.val then c2 else if 1 ≤ s.val then c3 else c0)
  else if v.val = {N} then (if 1 ≤ s.val then c0 else c3)
  else if v.val = 0 then (if 2 ≤ s.val then c3 else c2)
  else if v.val = 1 then c1
  else if v.val = 2 then c2
  else if v.val = 5 ∧ 1 ≤ s.val then c3
  else if v.val = 6 ∧ 3 ≤ s.val then c2
  else if v.val = {N-1} ∧ 4 ≤ s.val then c2
  else if v.val % 2 = 1 then c0 else c1'''
    assert ''.join(body.split()) == ''.join(expected.split())
    def value(s,v):
        if v == N+1:
            return 2 if s >= 2 else 3 if s >= 1 else 0
        if v == N:
            return 0 if s >= 1 else 3
        if v == 0:
            return 3 if s >= 2 else 2
        if v == 1:
            return 1
        if v == 2:
            return 2
        if v == 5 and s >= 1:
            return 3
        if v == 6 and s >= 3:
            return 2
        if v == N-1 and s >= 4:
            return 2
        return 0 if v % 2 else 1
    fields = [{v:value(s,v) for v in H} for s in range(5)]
    assert all(C[u] != C[v] for C in fields for u in H for v in H[u])
    assert set(range(4,N,2)) | {0,1,2} <= component(H,fields[0],(1,2),0)
    assert {0,2} <= component(H,fields[0],(2,3),0)
    history = []
    commands = [((0,3),5,[5,N,N+1]), ((2,3),0,[0,N+1]),
                ((1,2),6,[6]), ((0,2),N-1,[N-1])]
    for s,(pair,root,expected_component) in enumerate(commands):
        C = fields[s]
        selected = component(H,C,pair,root)
        assert selected == set(expected_component)
        D = {v:c ^ pair[0] ^ pair[1] if v in selected else c for v,c in C.items()}
        assert D == fields[s+1]
        history.append(dict(pair=pair,root=root,component=sorted(selected)))
    # The shorter fan's g--h edge became a longer path with inactive vertices.
    assert N-1 not in H[6]
    missing_connection = component(H,fields[3],(0,2),N-1)
    assert 6 not in missing_connection
    C = fields[4]
    # Hub is forced to zero; the final right petal sees all four colours.
    assert [C[v] for v in (0,1,2)] == [3,1,2]
    assert {0,C[0],C[N-1],C[N-2]} == {0,1,2,3}
    last_right = g['petals'][-1]
    assert {N,0,N-1,N-2} <= set(stars[last_right])
    end_component = component(H,C,(2,3),N-1)
    assert {5,N-1} <= end_component
    selected = component(H,C,(0,1),8)
    assert selected == set(range(7,N-1))
    assert set(range(8,N,2)) <= selected and not selected & set(range(7))
    D = {v:c ^ 1 if v in selected else c for v,c in C.items()}
    assert all(D[u] != D[v] for u in H for v in H[u])
    history.append(dict(pair=(0,1),root=8,component=sorted(selected)))
    whole = {outside[v]:c for v,c in D.items()} | {N:0}
    for i in range(m):
        whole[N+1+2*i] = 3 if i == 0 else 1 if i == 1 else 2
        whole[N+2+2*i] = 2 if i == 0 else 1 if i == m-1 else 3
    assert set(whole) == set(range(len(stars)))
    assert all(whole[u] != whole[v] for u,ns in enumerate(stars) for v in ns)
    assert all(whole[outside[v]] == D[v] for v in H)
    return dict(label=name,extra_tail_pairs=r,hub_degree=2*m+3,
        native=native_info,collar=cone_info,
        three_remaining_rim_degrees=[len(stars[v]) for v in range(3)],
        prescribed_petal_degrees=[5]*(2*m),
        complete_initial_exterior=[fields[0][v] for v in H],
        complete_incoming_exterior=[C[v] for v in H],
        naive_edge_connection_failed=True,incoming_direct_extension_impossible=True,
        actual_barrier_component=sorted(end_component),physical_history=history,
        elementary_switches=len(history),whole_tail_component=sorted(selected),
        complete_final_exterior=[D[v] for v in H],complete_native_field=[whole[v] for v in range(len(stars))],
        same_complete_final_exterior=True,all_native_edges_proper=True,
        domain='Ordinary spherical occurrence; no internally-six-connected minimal-counterexample host is claimed.')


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
    preserved = (check_artifacts(prior['modules'])+check_artifacts(skeleton['modules'])+
                 check_artifacts(model['kernel']))
    log = (args.kernel_report.parent/'FanTailResetAudit.log').read_text()
    match = re.search(r'Fan tail reset: (\d+) generic roots, (\d+) native roots;\s*(\d+) declarations;',log)
    assert match and match.group(1,2) == ('6','12')
    source = (DIRECTORY/'FanTailResetNative.lean').read_text()
    result = dict(status='SHARED_UNBOUNDED_FAN_TAIL_BRANCH_WITH_PHYSICAL_CONSUMERS',
        modules=report['modules'],native_code_generation=False,
        audit=dict(generic_roots=6,native_roots=12,declarations=int(match[3]),
                   allowed_axioms=['propext','Classical.choice','Quot.sound']),
        theorem_scope='Any positive number r of extra tail pairs; one common whole '
            'current exterior, the stated fixed prefix, zero/two tail hats beginning '
            'zero and ending two, free tail ports one, ordered boundary and an actual '
            'two/three component joining port five to the last hat. A shared zero/one '
            'phase gives complete reconstruction. If all nonlast tail hats are zero, '
            'the boundary path supplies one actual component and exactly one switch.',
        interface_ports='2*r+8; unbounded and retained jointly',
        fixed_native_consumers=[control(source,'Nine',1),control(source,'Eleven',2)],
        original_complete_assembly_preserved=dict(coverage_entries=633,
            original_certificates=532,rules=32,matched_artifact_pairs=preserved),
        new_original_certificate_removals=0,new_colouring_tables=False,
        source_census=False,kernel_seconds_saved_credited=0,
        remaining='The component barrier is one explicitly observed branch. The '
            'universal source-selection/finishing argument for higher fan hubs, even '
            'hub degrees, one-six variants, native higher-hub smaller-map admission '
            'and strict dart descent, and compact universal coverage remain open. '
            'No new configuration oracle or removal is credited.')
    text = json.dumps(result,indent=2)+'\n'
    if args.output:
        args.output.write_text(text)
    print(text,end='')


if __name__ == '__main__':
    main()
