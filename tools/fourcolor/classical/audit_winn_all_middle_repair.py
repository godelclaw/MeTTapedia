#!/usr/bin/env python3
"""Replay actual native consumers and complementary-component transport in Winn A(5).

The universal source repair is proved in Lean. These checks verify the
published small geometric inputs, actual current component switches and
compatible reconstruction retaining the complete final exterior.
"""
from argparse import ArgumentParser
from pathlib import Path
from hashlib import sha256
import json

from bounded_fan_geometry import geometry, extend
from audit_joint_component_update import rotation
from audit_capped_triangle_strip import from_faces
from audit_winn_mixed_pair_repair import family
from audit_winn_end_mixed_repair import literal

if not __debug__:
    raise SystemExit('Run without optimization: assertions are audit checks.')

def adaptive_all_middle(H,initial):
 fan=geometry(7)
 C=dict(initial);history=[];labels=[]
 def component(pair,r):
  assert C[r] in pair
  S={r};todo=[r]
  while todo:
   for v in H[todo.pop()]-S:
    if C[v] in pair:S.add(v);todo.append(v)
  return S
 def switch(pair,r,label):
  nonlocal C
  K=component(pair,r);D={v:C[v]^pair[0]^pair[1] if v in K else C[v] for v in H}
  assert all(D[u]!=D[v] for u in H for v in H[u])
  history.append(dict(label=label,pair=pair,root=r,component=sorted(K),before=[C[i] for i in range(8)],after=[D[i] for i in range(8)]))
  labels.append(label);C=D
 def check(w):assert [C[i] for i in range(8)]==w,(labels,[C[i] for i in range(8)],w)
 def finish():
  full=extend(fan,{i:C[i] for i in range(8)})
  assert full is not None,(labels,[C[i] for i in range(8)])
  assert len(history)<=6
  return dict(history=history,final_complete_exterior=C,joint_core={v:full[v] for v in fan['core']})
 check([2,1,2,0,1,0,1,0])
 if 6 not in component((1,2),4):
  switch((1,2),4,'e separated from g');return finish()
 switch((0,3),5,'f isolated by e-g');check([2,1,2,0,1,3,1,0])
 A=component((2,3),0)
 if 2 in A:
  switch((0,1),1,'b isolated by a-c');check([2,0,2,0,1,3,1,0]);return finish()
 if 5 in A:
  switch((0,1),6,'g-h isolated by a-f');check([2,1,2,0,1,3,0,1]);return finish()
 switch((2,3),0,'a avoids c and f');check([3,1,2,0,1,3,1,0])
 F=component((0,3),5)
 if 3 in F:
  switch((1,2),4,'e isolated by d-f');check([3,1,2,0,2,3,1,0])
  if 2 in component((0,2),7):
   switch((1,3),0,'a-b isolated by c-h A');check([1,3,2,0,2,3,1,0]);return finish()
  switch((0,2),7,'h avoids c A');check([3,1,2,0,2,3,1,2])
  K=component((2,3),7)
  if 2 in K:
   switch((0,1),1,'b isolated by c-h A2');check([3,0,2,0,2,3,1,2]);return finish()
  if 5 in K:
   switch((0,1),6,'g isolated by f-h');check([3,1,2,0,2,3,0,2]);return finish()
  switch((2,3),7,'a-h avoid c and f');check([2,1,2,0,2,3,1,3]);return finish()
 if 7 in F:
  switch((1,2),6,'g isolated by f-h B');check([3,1,2,0,1,3,2,0])
  if 2 in component((0,2),7):
   switch((1,3),0,'a-b isolated by c-h B');check([1,3,2,0,1,3,2,0]);return finish()
  switch((0,2),7,'g-h avoid c B');check([3,1,2,0,1,3,0,2])
  A=component((0,3),0)
  if 6 in A:
   switch((1,2),7,'h isolated by a-g');check([3,1,2,0,1,3,0,1]);return finish()
  if 3 in A:
   old=component((0,3),5)
   switch((1,2),1,'b-c isolated by a-d');check([3,2,1,0,1,3,0,2])
   assert component((0,3),5)==old
   switch((0,3),5,'f-g complementary component unchanged');check([3,2,1,0,1,0,3,2]);return finish()
  switch((0,3),0,'a avoids d and g');check([0,1,2,0,1,3,0,2])
  if 2 in component((0,2),0):
   switch((1,3),1,'b isolated by a-c B');check([0,3,2,0,1,3,0,2]);return finish()
  switch((0,2),0,'a-g-h avoid c B');check([2,1,2,0,1,3,2,0]);return finish()
 switch((0,3),5,'f avoids both d and h');check([3,1,2,0,1,0,1,0]);return finish()


def replay(stars, exterior, cone, initial):
    fan = geometry(7)
    outside = sorted(set(range(len(stars))) - set(fan['core']))
    assert len(outside) == len(exterior) == len(initial)
    H = {v: set(ns) for v, ns in enumerate(exterior)}
    assert exterior == [[outside.index(w) for w in stars[v] if w in outside] for v in outside]
    for v in range(len(stars)):
        local = set(fan['adjacency'].get(v, ()))
        if v in outside:
            local |= {outside[w] for w in H[outside.index(v)]}
        assert set(stars[v]) == local
    assert all(initial[u] != initial[v] for u in H for v in H[u])
    assert [initial[i] for i in range(8)] == [2,1,2,0,1,0,1,0]
    assert extend(fan, {i: initial[i] for i in range(8)}) is None
    native_info, cone_info = rotation(stars), rotation(cone)
    assert native_info['euler'] == cone_info['euler'] == 2
    centre = len(H)
    assert len(cone) == centre+1 and cone[centre] == list(range(8))
    for v in H:
        assert set(cone[v]) == H[v] | ({centre} if v < 8 else set())
    result = adaptive_all_middle(H, initial)
    final = result['final_complete_exterior']
    whole = {outside[i]: final[i] for i in H}
    whole.update(result['joint_core'])
    assert set(whole) == set(range(len(stars)))
    assert all(whole[u] != whole[v] for u, ns in enumerate(stars) for v in ns)
    assert all(whole[outside[i]] == final[i] for i in H)
    return dict(native=native_info, cone=cone_info, physical_history=result['history'],
                history_length=len(result['history']), same_complete_exterior=True,
                complete_native_field_proper=True, initial_direct_extension=False)


def complementary_control():
    # This is a later internal state of the same argument, not its source.
    fan = geometry(7)
    cap = [[0,2,1],[0,3,2],[0,7,3],[3,7,4],[4,6,5],[4,7,6]]
    sphere = from_faces(fan['faces'][:-1]+cap, cap[-1][::-1])
    H = {v: sphere['adjacency'][v] & set(range(8)) for v in range(8)}
    C = dict(enumerate([3,1,2,0,1,3,0,2]))
    def component(pair, root):
        seen, todo = {root}, [root]
        while todo:
            for v in H[todo.pop()] - seen:
                if C[v] in pair:
                    seen.add(v)
                    todo.append(v)
        return seen
    assert component((0,3), 0) == {0,3}
    second = component((0,3), 5)
    first = component((1,2), 1)
    assert first == {1,2} and second == {5,6}
    for v in first:
        C[v] ^= 3
    assert all(C[u] != C[v] for u in H for v in H[u])
    assert component((0,3), 5) == second
    for v in second:
        C[v] ^= 3
    assert all(C[u] != C[v] for u in H for v in H[u])
    assert extend(fan, C) is not None
    return dict(native=rotation([sphere['stars'][v] for v in range(13)]),
                stage_source=[3,1,2,0,1,3,0,2], first_component=sorted(first),
                same_complementary_component=sorted(second), physical_steps=2,
                complete_reconstruction=True, scope='Internal branch control, not initial source.')


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--kernel-report', type=Path)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    repo = Path(__file__).resolve().parents[3]
    directory = repo / 'lean/fourcolor-classical/MettapediaFourColor'
    source = (directory / 'FanAllMiddleNative.lean').read_text()
    base = (directory / 'FanMixedPairNative.lean').read_text()
    modules = ['KempeComplementaryTransport', 'FanAllMiddleRepair',
               'FanAllMiddleNative', 'FanAllMiddleAudit']
    consumers = [replay(literal(source, 'nativeStars'), literal(source, 'exteriorStars'),
                        literal(source, 'coneStars'), dict(enumerate(literal(source, 'initialValue')))),
                 replay(family(base, 'nativeStars', 2), family(base, 'exteriorStars', 2),
                        family(base, 'coneStars', 2), dict(enumerate(literal(source, 'largeInitialValue'))))]
    assert [x['native']['minimum_degree'] for x in consumers] == [4,5]
    result = dict(status='ALL_MIDDLE_PHYSICAL_FAN_REPAIR_WITH_NATIVE_CONSUMERS',
        source_sha256={m: sha256((directory/(m+'.lean')).read_bytes()).hexdigest() for m in modules},
        source=[2,1,2,0,1,0,1,0],
        theorem_scope='Degree-seven four-petal fan; every whole source field supplied by an '
                      'actual spherical collar reaches full reconstruction in at most six '
                      'current-component switches. The entire final exterior is retained.',
        consumers=consumers, complementary_branch=complementary_control(),
        finite_terminal_constructions=12,
        new_original_certificate_removals=0,
        complete_assembly=dict(coverage_entries=633, original_certificates=533, rules=32),
        remaining='Other source coverage at higher widths, even-degree and one-six variants, '
                  'generic native planar quotient and strict dart descent, and full fan oracle.')
    if args.kernel_report:
        report = json.loads(args.kernel_report.read_text())
        assert report['completed']
        assert [x['module'] for x in report['modules']] == ['MettapediaFourColor.'+m for m in modules]
        assert all(x['exit_code'] == 0 and x['source_sha256'] == result['source_sha256'][m]
                   for x,m in zip(report['modules'],modules))
        result['kernel'] = [{key: x[key] for key in ('module','source_sha256','olean_sha256',
                            'olean_bytes','frontend_wall_seconds')} for x in report['modules']]
    text = json.dumps(result,indent=2)+'\n'
    if args.output:
        args.output.write_text(text)
    print(text,end='')


if __name__ == '__main__':
    main()
