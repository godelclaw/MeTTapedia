#!/usr/bin/env python3
"""Replay selected finishing failures and repairs on the three-hole piece.

The initial maps are literal fan-filled spheres. Preparation and every query
use current actual components. Compatible five-vertex reselection is counted
separately; two recorded queries do not mean a two-switch full repair.
Only the selected inputs are tested. This is independent program evidence;
StripAdjacentAudit checks the conditional mathematical law and two consumers.
"""
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path
import re
import time

from audit_actual_fibre_supply import physical_steps
from audit_diamond_sources import require
from audit_five_triangle_collapse import graph
from audit_independent_repair import complete_patch
from audit_joint_prefix_supply import flipped_faces
from audit_neighbour_release import vector
from audit_strip_hole_input import rotation_faces
from probe_flat_pairs import geometry

ROOT = Path(__file__).resolve().parents[3]
HERE = Path(__file__).resolve().parent
MODULES = ROOT / 'lean/fourcolor-classical/MettapediaFourColor'
started = time.monotonic()
inputs = json.loads((HERE/'adjacent-release-inputs.json').read_text())
raw = (HERE/'D0099.conf').read_bytes()
require(sha256(raw).hexdigest() == inputs['source_sha256'], 'Changed source pin')
ring, source = graph(raw)
base = rotation_faces(vector((MODULES/'StripHighPortExample.lean').read_text(),'star'))
models = {}
for edge in ((3,14),(12,15)):
    darts,_,_,_ = geometry(base)
    faces = flipped_faces(base,edge,(darts[edge][1],darts[edge[::-1]][1]))
    _,ambient,_,_ = geometry(faces)
    require(len(ambient) == 39 and all(len(row) >= 5 for row in ambient.values()),
            'Wrong ambient class')
    read = lambda v: v if v < ring else v + 20
    require(all(ambient[read(v)] == {read(w) for w in source[v]}
                for v in range(ring,len(source))), 'Incomplete source stars')
    hole,kept = {},[]
    for f in faces:
        if 38 not in f: kept.append(tuple(f))
        else:
            k = f.index(38)
            hole[f[(k+1)%3]] = f[(k+2)%3]
    cycle = [0]
    while hole[cycle[-1]] != 0: cycle.append(hole[cycle[-1]])
    require(cycle == [0,10,37,36,1], 'Changed hole geometry')
    _,smaller,_,_ = geometry(kept+[(0,cycle[i],cycle[i+1]) for i in range(1,4)])
    omitted = {31,33,36}
    deleted = tuple(frozenset(ambient[v])-{38} for v in range(38))
    joint = tuple(frozenset(ambient[v])-omitted if v not in omitted else frozenset()
                  for v in range(39))
    models['flip-'+str(edge)] = (ambient,smaller,deleted,joint)

def proper(adj,c):
    return all(c[u] != c[v] for u,row in enumerate(adj) for v in row)

def component(adj,c,a,b,root):
    require(c[root] in (a,b), 'Inactive component root')
    found,todo = {root},[root]
    while todo:
        new = {v for v in adj[todo.pop()] if c[v] in (a,b)}-found
        found |= new
        todo.extend(new)
    return found

def switch(adj,c,a,b,K):
    d = bytes(x ^ (a^b) if v in K else x for v,x in enumerate(c))
    require(proper(adj,d), 'Improper physical switch')
    return d

@lru_cache(None)
def full(word):
    answer = complete_patch(source,word)
    return None if answer is None else bytes(answer)

def witnesses(joint,exterior):
    c = list(exterior[:31])+[0]*8
    spine = (32,34,35,37,38)
    for v in spine: c[v] = -1
    def visit():
        todo = [v for v in spine if c[v] < 0]
        if not todo:
            yield bytes(c)
            return
        choices = [(v,set(range(4))-{c[w] for w in joint[v] if c[w] >= 0}) for v in todo]
        v,allowed = min(choices,key=lambda row:(len(row[1]),row[0]))
        for colour in sorted(allowed):
            c[v] = colour
            yield from visit()
        c[v] = -1
    yield from visit()

def relevant_steps(joint,c):
    return ((d,s) for d,s in physical_steps(joint,c) if s[2] & ((1<<31)-1))

def record_step(step):
    return {'pair':list(step[:2]),'support':[v for v in range(39) if step[2]>>v&1]}

reports = []
for row in inputs['inputs']:
    ambient,smaller,deleted,joint = models[row['model']]
    initial = bytes(row['initial'])
    require(len(initial) == 38 and all(initial[u] != initial[v]
        for u,star in smaller.items() for v in star), 'Improper induction input')
    c = initial
    for command in row['preparation']:
        a,b = command['pair']
        c = switch(deleted,c,a,b,component(deleted,c,a,b,command['root']))
    require(c == bytes(row['prepared']) and c[0] in (c[36],c[37]),
            'Preparation endpoint differs')
    require(full(c[:ring]) is None, 'Input already closes')
    old_steps = list(physical_steps(deleted,c))
    require(all(full(d[:ring]) is None for d,_ in old_steps),
            'Seven-vertex one-query failure did not replay')
    require(all(full(e[:ring]) is None for d,_ in old_steps
        for e,_ in physical_steps(deleted,d)), 'Seven-vertex two-query failure did not replay')
    choices = list(witnesses(joint,c))
    require(bool(choices), 'Missing joint five-vertex witness')
    answer = None
    for prepared in choices:
        require(proper(joint,prepared), 'Improper five-vertex preparation')
        for middle,first in relevant_steps(joint,prepared):
            if full(middle[:ring]) is not None:
                answer = (prepared,first,middle,None,middle)
                break
            for selected in witnesses(joint,middle):
                for out,second in relevant_steps(joint,selected):
                    if full(out[:ring]) is not None:
                        answer = (prepared,first,selected,second,out)
                        break
                if answer: break
            if answer: break
        if answer: break
    require(answer is not None, 'Open-piece finishing failed')
    prepared,first,selected,second,out = answer
    inside = full(out[:ring])
    actual = out[:31]+inside[11:]
    require(all(actual[u] != actual[v] for u,star in ambient.items() for v in star),
            'Joint whole-map reconstruction failed')
    reports.append({'model':row['model'], 'five_witnesses':len(choices),
        'first':record_step(first), 'middle_five_reselected':
            second is not None and selected != switch(joint,prepared,*first[:2],
                {v for v in range(39) if first[2]>>v&1}),
        'second':None if second is None else record_step(second),
        'endpoint_boundary':list(out[:ring]), 'reconstructed_core':list(inside[11:])})

record = {'classification':'INDEPENDENT_PROGRAM_CHECK; SELECTED INPUTS ONLY',
    'source_sha256':inputs['source_sha256'],
    'inputs_sha256':sha256((HERE/'adjacent-release-inputs.json').read_bytes()).hexdigest(),
    'fixture_sha256':sha256((MODULES/'StripHighPortExample.lean').read_bytes()).hexdigest(),
    'scope':'Twelve selected inputs. Two fresh single-component queries fail with seven vertices retained and no intermediate internal reselection. At most two fresh open-piece queries succeed when jointly compatible five-vertex choices are allowed. Their reconfiguration has additional physical-history cost. No uniform query bound, selector, family reduction or coverage gain is asserted.',
    'inputs_checked':len(reports), 'reports':reports,
    'seconds':round(time.monotonic()-started,3)}
encoded = re.sub(r'\[\n\s*(?:\d+,\n\s*)*\d+\n\s*\]',
    lambda match: '['+','.join(re.findall(r'\d+',match[0]))+']',json.dumps(record,indent=2))
(HERE/'adjacent-release-audit.json').write_text(encoded+'\n')
print(json.dumps({'checked':len(reports),'seconds':record['seconds'],
    'middle_reselections':sum(r['middle_five_reselected'] for r in reports)},indent=2))
