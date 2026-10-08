#!/usr/bin/env python3
"""Replay geometric preparation on all fan inputs in seven specified spheres.

Components are recomputed in the current whole deleted-vertex colouring.
The result is closing OR a prepared end, not a full repair after preparation.
The general preparation law and joint-witness consumer are checked in Lean
by StripHolePreparationAudit; this census is an independent program check.
"""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import time

from audit_actual_fibre_supply import normalized_colourings
from audit_diamond_sources import require
from audit_five_triangle_collapse import graph
from audit_joint_prefix_supply import flipped_faces
from audit_neighbour_release import vector
from audit_strip_hole_input import rotation_faces
from probe_flat_pairs import geometry

ROOT = Path(__file__).resolve().parents[3]
HERE = Path(__file__).resolve().parent
MODULES = ROOT / 'lean/fourcolor-classical/MettapediaFourColor'
SOURCE_SHA = '932265e50ca2493734dc03f20b4259d6506e968b6cbd8bc16b48f9f53083ae82'
started = time.monotonic()
raw = (HERE / 'D0099.conf').read_bytes()
require(sha256(raw).hexdigest() == SOURCE_SHA, 'Changed D0099 source pin')
ring, source = graph(raw)
require((ring,len(source)) == (11,19), 'Wrong source dimensions')
fixture_paths = ('StripHighPortExample.lean','StripHoleSurgeryExample.lean')
fixture_sha = {name: sha256((MODULES/name).read_bytes()).hexdigest() for name in fixture_paths}
base = rotation_faces(vector((MODULES/fixture_paths[0]).read_text(),'star'))
models = [{'label':'high-port','faces':base}]
for edge in ((3,14),(12,15),(14,20),(18,20),(18,28)):
    darts,_,_,_ = geometry(base)
    opposite = (darts[edge][1],darts[edge[::-1]][1])
    models.append({'label':'flip-'+str(edge),'faces':flipped_faces(base,edge,opposite)})
models.append({'label':'three-switch-stress','faces':rotation_faces(
    vector((MODULES/fixture_paths[1]).read_text(),'ambientStar'))})
reports = []

def component(adj, c, a, b, root):
    assert c[root] in (a,b)
    reached, todo = {root}, [root]
    while todo:
        u = todo.pop()
        new = {v for v in adj[u] if c[v] in (a,b)} - reached
        reached |= new
        todo.extend(new)
    return reached

def swap(adj,c,a,b,K):
    out = bytes(x ^ (a^b) if i in K else x for i,x in enumerate(c))
    assert all(out[u] != out[v] for u,row in enumerate(adj) for v in row)
    return out

for model in models:
    _,ambient,_,_=geometry(model['faces'])
    require(all(len(row) >= 5 for row in ambient.values()), 'Minimum degree changed')
    read = lambda v: v if v < ring else v + 20
    for v in range(ring, len(source)):
        require(ambient[read(v)] == {read(w) for w in source[v]}, 'Incomplete source core star')
    assert set(ambient[38]) == {0,1,36,37,10}
    hole, kept = {}, []
    for f in model['faces']:
        if 38 not in f:
            kept.append(tuple(f))
        else:
            k = f.index(38)
            hole[f[(k+1)%3]] = f[(k+2)%3]
    cycle=[0]
    while hole[cycle[-1]] != 0:
        cycle.append(hole[cycle[-1]])
    assert cycle == [0,10,37,36,1]
    _,smaller,_,_=geometry(kept+[(0,cycle[i],cycle[i+1]) for i in range(1,4)])
    small=tuple(frozenset(smaller[i]) for i in range(38))
    deleted=tuple(frozenset(ambient[i])-{38} for i in range(38))
    require({1,15} <= small[0] and 15 in small[1], 'Normalization triangle changed')
    states,nodes=normalized_colourings(small)
    counts=Counter()
    for initial in states:
        c=initial
        switches=0
        a,x,y=c[0],c[36],c[37]
        assert len({a,x,y}) == 3
        b=next(v for v in range(4) if v not in (a,x,y))
        assert c[1] in (y,b) and c[10] in (x,b)
        counts['checked']+=1
        if (c[1],c[10])==(y,x):
            assert b not in {c[v] for v in ambient[38]}
            counts['direct_closing']+=1
            continue
        if (c[1],c[10])==(b,b):
            counts['outer_repeat']+=1
            K=component(deleted,c,a,x,0)
            if 36 not in K:
                out=swap(deleted,c,a,x,K)
                assert a not in {out[v] for v in ambient[38]}
                counts['outer_repeat_one_switch_closes']+=1
                continue
            L=component(deleted,c,b,y,1)
            assert 37 not in L and 10 not in L
            c=swap(deleted,c,b,y,L)
            switches+=1
            assert (c[0],c[1],c[36],c[37],c[10])==(a,y,x,y,b)
            counts['outer_repeat_forced_conversion']+=1
        if c[1]==b and c[10]==x:
            unique, endpoint, repeated = 37,1,36
            lock_pair=(b,y)
            prepare_pair=(a,x)
            missing=y
            counts['left_case']+=1
        else:
            assert (c[1],c[10])==(y,b)
            unique, endpoint, repeated = 36,10,37
            lock_pair=(b,x)
            prepare_pair=(a,y)
            missing=x
            counts['right_case']+=1
        K=component(deleted,c,*lock_pair,unique)
        if endpoint not in K:
            out=swap(deleted,c,*lock_pair,K)
            assert missing not in {out[v] for v in ambient[38]}
            switches+=1
            assert switches <= 2
            counts['closing_after_connection_test']+=1
        else:
            L=component(deleted,c,*prepare_pair,0)
            assert repeated not in L
            out=swap(deleted,c,*prepare_pair,L)
            assert out[0] == out[repeated] and len({out[v] for v in ambient[38]})==4
            switches+=1
            assert switches <= 2
            counts['geometrically_forced_preparation']+=1
    assert counts['checked'] == (counts['direct_closing'] + counts['outer_repeat_one_switch_closes'] + counts['closing_after_connection_test'] + counts['geometrically_forced_preparation'])
    report={'label':model['label'],'faces_sha256':sha256(json.dumps(model['faces'],separators=(',',':')).encode()).hexdigest(),'inputs':len(states),'search_nodes':nodes,'counts':dict(sorted(counts.items()))}
    reports.append(report)
    print(model['label'],dict(counts),'seconds',round(time.monotonic()-started,3),flush=True)
total = sum(row['inputs'] for row in reports)
prepared = sum(row['counts'].get('geometrically_forced_preparation',0) for row in reports)
result = {
    'classification':'INDEPENDENT_BOUNDED_PROGRAM_CHECK',
    'source_sha256':SOURCE_SHA,
    'fixture_sha256':fixture_sha,
    'models':reports,
    'totals':{'induction_inputs':total,'closed':total-prepared,'prepared':prepared},
    'seconds':time.monotonic()-started,
    'scope':'All smaller-map colourings up to palette renaming on seven fixed spheres. At most two fresh actual component switches give closing or preparation. Prepared-end finishing, a varying internal family and occurrence coverage remain open.',
    'kernel_audit':'MettapediaFourColor.StripHolePreparationAudit',
    'new_strategy_table_bytes':0}
(HERE/'hole-preparation-audit.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result['totals']),flush=True)
