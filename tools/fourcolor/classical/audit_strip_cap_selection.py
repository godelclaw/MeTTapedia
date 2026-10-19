#!/usr/bin/env python3
"""Replay a physical obstruction to the two-cap strip repair premise.

The complete parent and its prescribed-degree rotation are obtained from the
existing capped-strip generator and checked against the pinned RSST source.
A nine-port triangulated exterior is glued with the opposite orientation.
Only small witnesses and counts are retained, not colouring search tables.

The obstruction concerns a stronger repair domain, not strip reducibility.
The configuration mathematics is due to Robertson, Sanders, Seymour and
Thomas; Gonthier and Werner; and Chris Emery's Lean port. Original RSST data
is obtained separately and is not redistributed by this program.
"""

import argparse
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import re

from audit_capped_triangle_strip import (
    ROOT, actual_end_extension, from_faces, geometry, map_iso, proper,
    verify_rotations,
)
from configuration_map_isomorphism import EXPECTED_HASHES, records
from diamond_coloring_alternatives import colorings

if not __debug__:
    raise SystemExit('Run without Python optimization: assertions are audit checks.')

LEAN = Path('lean/fourcolor-classical/MettapediaFourColor/TriangleStripCapSelectionObstruction.lean')
INITIAL = [0,1,2,1,3,1,2,1,3,3,0,2,3,2]
MEMORY = [
    [0,1,0,1,0,1,2,3,2,2,3,1,0,2],
    [0,1,0,1,0,1,2,3,2,3,2,1,0,3],
]


def trace(values):
    return [a ^ b for a,b in zip(values,values[1:]+values[:1])]


def replay(configurations):
    raw = configurations.read_bytes()
    assert sha256(raw).hexdigest() == EXPECTED_HASHES['configurations']
    parent = geometry('L')
    bridge = map_iso(parent,records(raw.decode())[6])
    assert bridge is not None
    ring = parent['ring']
    r = len(ring)
    assert r == 9 and parent['adjacency'][9] >= {0,1,2}
    faces = [[0,j,j+1] for j in range(1,r-1)]
    exterior = from_faces(faces+[ring[::-1]],ring)
    verify_rotations(exterior)
    assert 2 in exterior['adjacency'][0]
    # The opposite orientation glues actual facial triangles into a sphere.
    sphere_faces = parent['faces'][:-1]+[f[::-1] for f in faces]
    sphere = from_faces(sphere_faces,sphere_faces[-1][::-1])
    assert sphere['adjacency'] == {
        v: parent['adjacency'][v] | exterior['adjacency'].get(v,set())
        for v in parent['adjacency']}
    assert proper(sphere['adjacency'],INITIAL)
    assert all(len(sphere['adjacency'][v]) == len(parent['adjacency'][v])
               for v in parent['core'])
    vertices,values = colorings(exterior['adjacency'])
    assert vertices == ring
    # Every exterior colouring forces a unique cap, regardless of history.
    for colours in values:
        assert len({colours[0],colours[1],colours[2]}) == 3
        assert len(set(range(4))-{colours[0],colours[1],colours[2]}) == 1
    _,full_values = colorings(sphere['adjacency'])
    assert tuple(INITIAL) in full_values

    target,operation = actual_end_extension(parent)
    rows=[]
    for source in MEMORY:
        assert proper(parent['adjacency'],source)
        a,b,c,f = operation['triangle']
        u,m,v,z = operation['fan']
        expanded=[]
        for cf in range(4):
            if cf in {source[a],source[b],source[c]}:
                continue
            intermediate=source+[cf]
            for cz in range(4):
                if cz not in {intermediate[u],intermediate[m],intermediate[v]}:
                    whole=intermediate+[cz]
                    assert proper(target['adjacency'],whole)
                    boundary=[whole[i] for i in target['ring']]
                    expanded.append(dict(new_boundary=boundary,trace=trace(boundary)))
        assert expanded
        rows.append(dict(parent_colouring=source,old_cap_colour=source[c],outputs=expanded))
    assert MEMORY[0][:r] == MEMORY[1][:r]
    assert MEMORY[0][9] != MEMORY[1][9]
    assert set(MEMORY[0][1:r]) == set(range(4))
    outputs=[{tuple(x['trace']) for x in row['outputs']} for row in rows]
    assert outputs[0].isdisjoint(outputs[1])
    # Removing all exterior diagonals admits both cap witnesses again.
    cycle={v:{(v-1)%r,(v+1)%r} for v in ring}
    assert all(proper(cycle,source[:r]) for source in MEMORY)
    # Corruption controls check the source witness and the geometric gluing.
    wrong=INITIAL.copy();wrong[9]=wrong[0]
    assert not proper(sphere['adjacency'],wrong)
    broken=deepcopy(exterior);broken['adjacency'][0].remove(2)
    try:
        verify_rotations(broken)
    except AssertionError:
        pass
    else:
        raise AssertionError('One-sided missing edge was accepted')
    source=(ROOT/LEAN).read_text()
    literal=re.search(r'def parentValues.*?\!\[([^]]+)\]',source,re.S).group(1)
    assert [int(c) for c in re.findall(r'c([0-3])',literal)] == INITIAL
    literal=re.search(r'def stars.*?:=\s*\!\[(.*?)\]\n',source,re.S).group(1)
    stars=[[int(v) for v in re.findall(r'\d+',row)] for row in re.findall(r'\[([^]]+)\]',literal)]
    for v,row in enumerate(stars):
        expected=exterior['stars'][v]
        at=expected.index(row[0])
        assert row == expected[at:]+expected[:at]
    assert len(stars) == len(ring)
    return dict(
        evidence='Finite program replay; the logical obstruction and disk closure are proved in the named Lean leaf.',
        configurations_sha256=sha256(raw).hexdigest(),source_bridge=bridge,
        lean_source=str(LEAN),lean_sha256=sha256((ROOT/LEAN).read_bytes()).hexdigest(),
        script_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
        exterior=dict(vertices=r,edges=sum(map(len,exterior['adjacency'].values()))//2,
                      inner_triangles=len(faces),ordered_boundary=ring,
                      chord=[0,2],colourings_with_vertex_zero_fixed=len(values)),
        joined_sphere=dict(vertices=len(sphere['adjacency']),faces=len(sphere_faces),
                           colourings_with_vertex_zero_fixed=len(full_values),
                           initial_colouring=INITIAL,all_core_degrees_retained=True),
        joint_memory=dict(ordinary_branch=True,shared_boundary=MEMORY[0][:r],
                          operation=operation,rows=rows,output_trace_sets_disjoint=True),
        negative_controls_rejected=2,
        cycle_without_diagonals_admits_both_caps=True,
        scope='The stronger two-cap repair domain is unreachable in this physical exterior. Full strip repair and end-growth preservation remain open; no minimal-counterexample claim is made.')


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--configurations',type=Path,required=True)
    output=parser.add_mutually_exclusive_group(required=True)
    output.add_argument('--output',type=Path)
    output.add_argument('--check',type=Path)
    args=parser.parse_args()
    result=replay(args.configurations)
    if args.output:
        assert args.output.resolve() != args.configurations.resolve()
        args.output.write_text(json.dumps(result,indent=2)+'\n')
    else:
        assert json.loads(args.check.read_text()) == result
    print(json.dumps({k:result[k] for k in ('exterior','joined_sphere','scope')},indent=2))


if __name__ == '__main__':
    main()
