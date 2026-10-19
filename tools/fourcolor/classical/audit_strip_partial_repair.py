#!/usr/bin/env python3
"""Replay a rigid whole-source obstruction and a three-switch partial repair.

This performs no colouring search or class enumeration. Six connected walks
certify palette rigidity; three saturated components certify the partial route.
The capped-strip generator supplies complete cyclic stars. Both source bridges
are checked against the pinned RSST data, obtained separately rather than
redistributed. The configuration mathematics is due to Robertson, Sanders,
Seymour and Thomas; Gonthier and Werner; and Chris Emery's Lean port.

The result concerns whole-source witness transport at the specified end flip,
not a counterexample to strip reducibility or exterior-class repair.
"""

import argparse
from hashlib import sha256
import json
from pathlib import Path

from audit_capped_triangle_strip import (
    ROOT, actual_end_extension, from_faces, geometry, map_iso, proper,
)
from configuration_map_isomorphism import EXPECTED_HASHES, records

if not __debug__:
    raise SystemExit('Run without Python optimization: assertions are audit checks.')

LEAN = Path('lean/fourcolor-classical/MettapediaFourColor/TriangleStripPartialRepair.lean')
INITIAL = [0,1,2,0,3,0,2,0,3,3,1,2,3,2,3,2]
RESTORED = [1,2,3,0,3,0,1,0,3,0,1,2,3,2,3,0]
CHAINS = [
    [0,1,3,10,3,1,5,1,7,1,0],
    [0,11,7,6,5,13,3,2,3,13,5,6,7,11,0,15,0],
    [0,8,7,12,5,4,3,4,5,12,7,8,0,9,0,14,0],
    [1,2,10,11,10,13,10,2,1,6,1,15,1],
    [1,4,1,8,1,9,10,12,10,9,1,14,1],
    [2,9,11,8,15,14,15,8,11,12,6,12,13,4,13,12,11,9,2],
]
PARTIAL = [([2,3],[2]),([1,2],[6,1,15]),([0,1],[0,15])]
TARGET_MAP = [14,15,8,7,6,5,4,3,2,1,0,11,9,10,12,13]


def walk_checked(adjacency, chain):
    return bool(chain) and all(v in adjacency[u] for u,v in zip(chain,chain[1:]))


def replay(configurations):
    raw = configurations.read_bytes()
    assert sha256(raw).hexdigest() == EXPECTED_HASHES['configurations']
    catalogue = records(raw.decode())
    parent = geometry('L')
    disk,operation = actual_end_extension(parent)
    parent_bridge = map_iso(parent,catalogue[6])
    target_bridge = map_iso(disk,catalogue[12])
    assert parent_bridge is not None and target_bridge is not None
    a,b,c,fresh = operation['triangle']
    u,m,v,fan = operation['fan']
    assert [a,b,c,fresh,u,m,v,fan] == [0,1,9,14,8,0,14,15]
    cycle = disk['ring'][2:]+disk['ring'][:2]
    outside = [[cycle[0],cycle[i+1],cycle[i]] for i in range(1,len(cycle)-1)]
    source_faces = parent['faces'][:-1]+[[b,a,fresh],[a,u,fan],[fresh,a,fan]]+outside
    target_faces = disk['faces'][:-1]+outside
    source = from_faces(source_faces,source_faces[-1][::-1])
    target = from_faces(target_faces,target_faces[-1][::-1])
    s,t = source['adjacency'],target['adjacency']
    assert len(s) == len(t) == 16 and len(source_faces) == len(target_faces) == 28
    assert all(len(face) == 3 for face in source_faces+target_faces)
    assert sum(map(len,s.values())) == sum(map(len,t.values())) == 84
    se = {frozenset((x,y)) for x,ns in s.items() for y in ns}
    te = {frozenset((x,y)) for x,ns in t.items() for y in ns}
    assert se-te == {frozenset((0,1))} and te-se == {frozenset((9,14))}
    assert all(s[x] == parent['adjacency'][x] for x in parent['core'])
    canonical = geometry('LR')
    assert sorted(TARGET_MAP) == list(range(16))
    assert all({TARGET_MAP[y] for y in ns} <= t[TARGET_MAP[x]]
               for x,ns in canonical['adjacency'].items())
    assert all({TARGET_MAP[y] for y in canonical['adjacency'][x]} == t[TARGET_MAP[x]]
               for x in canonical['core'])
    core_path = [0,9,11,10,12,13]
    assert [len(t[x]) for x in core_path] == [5,6,6,6,6,5]
    assert all((y in t[x]) == (i != j and abs(i-j) <= 2)
               for i,x in enumerate(core_path) for j,y in enumerate(core_path))

    assert proper(s,INITIAL) and INITIAL[9] == INITIAL[14]
    pairs = [(x,y) for x in range(4) for y in range(x+1,4)]
    for pair,chain in zip(pairs,CHAINS,strict=True):
        assert walk_checked(s,chain)
        assert set(chain) == {i for i,colour in enumerate(INITIAL) if colour in pair}

    # The only eliminated vertex is the old cap. Every subsequent state is
    # a proper colouring of this same induced graph, with actual components.
    keep = [i for i in range(16) if i != c]
    hole = {x:ns-{c} for x,ns in s.items() if x != c}
    colours = dict(enumerate(INITIAL))
    del colours[c]
    steps = []
    for pair,chain in PARTIAL:
        support = set(chain)
        assert walk_checked(hole,chain)
        assert all(colours[x] in pair for x in support)
        assert all(y in support for x in support for y in hole[x] if colours[y] in pair)
        colours = {x:sum(pair)-colour if x in support else colour
                   for x,colour in colours.items()}
        assert all(colours[x] != colours[y] for x,ns in hole.items() for y in ns)
        steps.append(dict(pair=pair,walk=chain,retained_colours=[colours[x] for x in keep]))
    assert set(range(4))-{colours[x] for x in t[c]} == {RESTORED[c]}
    assert all(colours[x] == RESTORED[x] for x in keep)
    assert proper(t,RESTORED) and proper(s,RESTORED)

    lean = (ROOT/LEAN).read_text()
    compact = ''.join(lean.split())
    colour_literal = lambda xs: '!['+','.join('c'+str(x) for x in xs)+']'
    for xs in [INITIAL,RESTORED]+[r['retained_colours'] for r in steps]:
        assert colour_literal(xs) in compact
    for rows in [source['stars'],target['stars']]:
        literal = '!['+','.join('['+','.join(map(str,rows[i]))+']' for i in range(16))+']'
        assert literal in compact
    # Rejection controls exercise the saturation and reconstruction guards.
    assert not all(INITIAL[y] not in (2,3) or y == 2 for y in s[2])
    wrong = RESTORED.copy()
    wrong[c] = wrong[fresh]
    assert not proper(t,wrong)
    assert not proper(t,INITIAL)
    return dict(
        source_configurations_sha256=sha256(raw).hexdigest(),
        lean_source_sha256=sha256(lean.encode()).hexdigest(),
        source_bridge=parent_bridge,target_bridge=target_bridge,operation=operation,
        exterior_triangles=outside,vertices=16,edges=42,faces=28,
        source_stars=[source['stars'][i] for i in range(16)],
        target_stars=[target['stars'][i] for i in range(16)],
        source_colours=INITIAL,rigidity_walks=CHAINS,deleted_vertex=c,
        retained_vertices=keep,partial_steps=steps,reconstructed_colours=RESTORED,
        checks=dict(complete_cyclic_stars=True,prescribed_core_degrees=True,
                    diagonal_flip_exact=True,all_six_supports_connected=True,
                    three_actual_components=True,reconstruction_proper=True,
                    rejection_controls=True,colouring_search_performed=False),
        scope='Whole-source Kempe histories cannot transport this starting witness; '
              'partial deletion and reconstruction succeeds. Not a strip reducibility refutation.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--configurations',type=Path,required=True)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--write',type=Path)
    mode.add_argument('--check',type=Path)
    args = parser.parse_args()
    receipt = replay(args.configurations)
    if args.write:
        args.write.write_text(json.dumps(receipt,indent=2)+'\n')
    else:
        assert json.loads(args.check.read_text()) == receipt
    print('PASS: exact strip end flip; whole-source rigidity; three partial switches; reconstruction.')


if __name__ == '__main__':
    main()
