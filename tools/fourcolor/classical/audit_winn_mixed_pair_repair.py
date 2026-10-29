#!/usr/bin/env python3
"""Replay the actual geometric consumers of Winn's adaptive mixed branch.

The Lean theorem uses current whole components and geometric separation.
This independent program checks the displayed rotations, complete source
fields, adaptive exchanges and final compatible reconstruction. It is not
a proof of the remaining source branches or the full bounded fan family.
"""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import ast
import json
import re

from audit_capped_triangle_strip import from_faces
from audit_joint_component_update import rotation
from bounded_fan_geometry import geometry, extend

if not __debug__:
    raise SystemExit('Run without optimization: assertions are audit checks.')


def family(source, name, index):
    body = source.split('def '+name+' :', 1)[1]
    body = re.split(r'\n(?=def |instance |theorem |private )', body, 1)[0]
    part = re.split(r'\n  \| [012] =>', body)[index+1].strip()
    if part.startswith('!'):
        part = part[1:]
    part = re.sub(r'\bc([0-3])\b', r'\1', part)
    return ast.literal_eval(part)


def adaptive(H, initial):
    C, history = dict(initial), []
    def component(pair, root):
        seen, todo = {root}, [root]
        while todo:
            for v in H[todo.pop()] - seen:
                if C[v] in pair:
                    seen.add(v)
                    todo.append(v)
        return seen
    def switch(pair, root):
        nonlocal C
        selected = component(pair, root)
        changed = {v: C[v] ^ pair[0] ^ pair[1] if v in selected else C[v] for v in H}
        assert all(changed[u] != changed[v] for u in H for v in H[u])
        history.append(dict(pair=pair, root=root, actual_component=sorted(selected),
                            before=[C[i] for i in range(8)], after=[changed[i] for i in range(8)]))
        C = changed
    if 2 not in component((2, 1), 4):
        switch((2, 1), 4)
    else:
        switch((0, 3), 3)
        assert [C[i] for i in range(8)] == [2, 1, 2, 3, 1, 0, 3, 0]
        if 5 not in component((0, 1), 7):
            switch((0, 1), 7)
        else:
            switch((2, 3), 6)
            assert [C[i] for i in range(8)] == [2, 1, 2, 3, 1, 0, 2, 0]
            if 2 not in component((2, 1), 4):
                switch((2, 1), 4)
            else:
                switch((0, 3), 3)
    assert len(history) <= 3
    return C, history


def expected(index):
    fan = geometry(7)
    if index < 2:
        cap = ([[0,7,1],[7,6,1],[6,5,1],[5,2,1],[5,4,2],[4,3,2]] if index == 0
               else [[0,7,1],[7,6,1],[6,2,1],[6,5,2],[5,4,2],[4,3,2]])
        faces = fan['faces'][:-1] + cap
    else:
        fresh, N = len(fan['adjacency']), 8
        faces = list(fan['faces'][:-1])
        for i in range(N):
            j = (i+1) % N
            faces.extend([[j,i,fresh+i],[fresh+j,j,fresh+i]])
        faces.extend([[fresh+v for v in reversed(f)] for f in fan['faces'][:-1]])
    return fan, from_faces(faces, faces[-1][::-1])


def consumer(source, index):
    stars = family(source, 'nativeStars', index)
    exterior = family(source, 'exteriorStars', index)
    cone = family(source, 'coneStars', index)
    initial = dict(enumerate(family(source, 'initialValue', index)))
    fan, sphere = expected(index)
    assert stars == [sphere['stars'][v] for v in range(len(stars))]
    outside = sorted(set(range(len(stars))) - set(fan['core']))
    assert len(exterior) == len(outside) == len(initial)
    assert exterior == [[outside.index(w) for w in stars[v] if w in outside] for v in outside]
    H = {v: set(ns) for v, ns in enumerate(exterior)}
    assert all(initial[u] != initial[v] for u in H for v in H[u])
    assert [initial[i] for i in range(8)] == [2,1,2,0,1,0,3,0]
    assert extend(fan, {i: initial[i] for i in range(8)}) is None
    # All original exterior edges remain; the only added cone edges join
    # the centre to the eight ordered ports.
    assert len(cone) == len(outside)+1
    centre = len(outside)
    assert cone[centre] == list(range(8))
    for v in range(centre):
        assert set(cone[v]) == H[v] | ({centre} if v < 8 else set())
        if v < 8:
            k = cone[centre].index(v)
            assert cone[centre][(k+1) % 8] == (v+1) % 8
    target_info, cone_info = rotation(stars), rotation(cone)
    assert target_info['euler'] == cone_info['euler'] == 2
    prepared, history = adaptive(H, initial)
    small = extend(fan, {i: prepared[i] for i in range(8)})
    assert small is not None
    whole = {outside[i]: prepared[i] for i in H}
    whole.update({v: small[v] for v in fan['core']})
    assert set(whole) == set(range(len(stars)))
    assert all(whole[u] != whole[v] for u, ns in enumerate(stars) for v in ns)
    assert all(whole[outside[i]] == prepared[i] for i in H)
    assert len(stars[8]) == 7 and all(len(stars[v]) == 5 for v in (9,10,11,12))
    if index == 2:
        assert target_info['minimum_degree'] == 5
    return dict(index=index, native=target_info, cone=cone_info,
                core_degrees=[7,5,5,5,5], initial_direct_extension=False,
                physical_history=history, history_length=len(history),
                final_whole_field_proper=True, same_complete_exterior=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--kernel-report', type=Path)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    repo = Path(__file__).resolve().parents[3]
    directory = repo / 'lean/fourcolor-classical/MettapediaFourColor'
    modules = ['FanEndMixedReconstruction', 'FanMixedPairRepair',
               'FanMixedPairNative', 'FanMixedPairAudit']
    source = (directory/'FanMixedPairNative.lean').read_text()
    result = dict(status='ACTUAL_ADAPTIVE_MIXED_FAN_REPAIR_REPLAY',
        source_sha256={m: sha256((directory/(m+'.lean')).read_bytes()).hexdigest() for m in modules},
        consumers=[consumer(source,i) for i in range(3)],
        theorem_scope='One mixed degree-seven source, in every exterior supplied by an actual '
                      'spherical collar; at most three actual component switches and full '
                      'compatible reconstruction. No favourable separation is assumed.',
        uniform_terminals=['After the separated-hat exchange, a joint formula works for every '
                           'number of pairs at least two, allowing the correlated tail hats '
                           'to have either colour zero or one.',
                           'Once the first free port has the end colour, a reset prefix joins '
                           'an arbitrary paired suffix with unrestricted free-port colours.'],
        remaining='Higher-degree and one-six source coverage, generic quotient admissibility, '
                  'strict native descent and full family oracle. Complete degree-seven '
                  'source coverage is proved separately in FanSevenSourceRepair.',
        new_original_certificate_removals=0,
        complete_assembly=dict(coverage_entries=633, original_certificates=533, rules=32))
    if args.kernel_report:
        report = json.loads(args.kernel_report.read_text())
        assert report['completed']
        assert [i['module'] for i in report['modules']] == ['MettapediaFourColor.'+m for m in modules]
        assert all(i['source_sha256'] == result['source_sha256'][m]
                   for i,m in zip(report['modules'],modules))
        result['kernel'] = [{k:i[k] for k in ('module','source_sha256','olean_sha256',
                            'olean_bytes','frontend_wall_seconds')} for i in report['modules']]
    text = json.dumps(result, indent=2)+'\n'
    if args.output:
        args.output.write_text(text)
    print(text,end='')


if __name__ == '__main__':
    main()
