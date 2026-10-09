#!/usr/bin/env python3
"""Replay actual stopped-row repair obstructions and successful longer histories.

Every component is computed on the current retained source, including closed
components. Boundary endpoints switch together with their entire component.
These finite program checks are not Lean proofs or universal repair laws.
"""
import argparse
import collections
import hashlib
import json
from pathlib import Path

import networkx as nx

from alternating_cycle_probe import cycles
from alternating_lobe_probe import data
from pentagonal_collar_boundary_probe import inspect

HERE=Path(__file__).resolve().parent

def edge(u,v):
    return tuple(sorted((u,v)))

def small_map(g,rho,row,shift):
 k=len(row)//2; cut=set(row)
 third=lambda v:next(w for w in g[v] if w not in cut)
 left=[third(row[2*i]) for i in range(k)]
 right=[third(row[2*i+1]) for i in range(k)]
 redirect={}
 for i in range(k):
  j=(i+shift)%k
  redirect[left[i],row[2*i]]=right[j]
  redirect[right[j],row[2*j+1]]=left[i]
 rotation={}
 for v in sorted(set(g)-cut):
  old=[min(g[v])]
  old.append(rho[v,old[0]][1]);old.append(rho[v,old[1]][1])
  rotation[v]=[redirect.get((v,w),w) for w in old]
 if any(len(set(ws))!=3 or v in ws for v,ws in rotation.items()):return None
 small=nx.Graph((v,w) for v,ws in rotation.items() for w in ws)
 alpha={(v,w):(w,v) for v,ws in rotation.items() for w in ws}
 rot={(v,w):(v,ws[(j+1)%3]) for v,ws in rotation.items() for j,w in enumerate(ws)}
 faces=cycles({d:rot[alpha[d]] for d in alpha})
 checks=dict(simple_cubic=all(small.degree(v)==3 for v in small),connected=nx.is_connected(small),bridges=list(nx.bridges(small)),euler=len(small)-small.number_of_edges()+len(faces))
 return small,left,right,rotation,checks

def boundary(left,right,c,shift):
 k=len(left);a=[c[edge(left[i],right[(i+shift)%k])] for i in range(k)]
 b=[a[(j-shift)%k] for j in range(k)]
 return tuple(v for p in zip(a,b) for v in p)

def ring_extension(word):
 prefix=[0]
 for c in word:prefix.append(prefix[-1]^c)
 if prefix[-1]:return None
 q=next((c for c in (1,2,3) if c not in prefix),None)
 return None if q is None else tuple(q^c for c in prefix[1:])

def proper(g,c):return set(c)=={edge(*e) for e in g.edges()} and all({c[edge(v,w)] for w in g[v]}=={1,2,3} for v in g)

def open_state(g,row,c,left,right,shift):
 k=len(left);word=boundary(left,right,c,shift);cut=set(row)
 kept={edge(u,v):c[edge(u,v)] for u,v in g.edges() if u not in cut and v not in cut}
 legs={2*i:(left[i],word[2*i]) for i in range(k)}
 legs.update({2*i+1:(right[i],word[2*i+1]) for i in range(k)})
 return kept,legs

def reconstruct(g,row,state):
 kept,legs=state;word=tuple(legs[i][1] for i in range(len(row)))
 ring=ring_extension(word)
 if ring is None:return None
 c=dict(kept)
 for j,v in enumerate(row):
  c[edge(v,legs[j][0])]=legs[j][1]
  c[edge(v,row[(j+1)%len(row)])]=ring[j]
 assert proper(g,c)
 return c

def actions(state):
 kept,legs=state
 for a,b in ((1,2),(1,3),(2,3)):
  h=nx.Graph();labels={}
  for e,c in kept.items():
   if c in (a,b):h.add_edge(*e);labels[frozenset(e)]=('edge',e)
  for i,(v,c) in legs.items():
   if c in (a,b):
    leaf=('port',i);h.add_edge(v,leaf);labels[frozenset((v,leaf))]=('port',i)
  for comp in nx.connected_components(h):
   touched=[i for i,(v,c) in legs.items() if ('port',i) in comp]

   assert len(touched) in (0,2)
   changed=dict(kept);newlegs=dict(legs)
   for u,v in h.subgraph(comp).edges():
    kind,key=labels[frozenset((u,v))]
    if kind=='edge':changed[key]=a^b^changed[key]
    else:
     w,c=newlegs[key];newlegs[key]=(w,a^b^c)
   yield (changed,newlegs),dict(pair=[a,b],ports=sorted(touched))

def statekey(state):
 kept,legs=state
 return tuple(kept[e] for e in sorted(kept))+tuple(legs[i][1] for i in sorted(legs))

def repair(g,row,start,maxdepth=2,maxstates=2000):
 if reconstruct(g,row,start):return start,[],1
 queue=collections.deque([(start,[])]);seen={statekey(start)}
 while queue and len(seen)<=maxstates:
  state,path=queue.popleft()
  if len(path)>=maxdepth:continue
  for changed,action in actions(state):
   key=statekey(changed)
   if key in seen:continue
   seen.add(key);history=path+[action]
   if reconstruct(g,row,changed):return changed,history,len(seen)
   queue.append((changed,history))
 return None,None,len(seen)

def validate_open(graph,row,state):
    kept,legs=state;cut=set(row)
    assert set(kept)=={edge(u,v) for u,v in graph.edges() if u not in cut and v not in cut}
    assert set(legs)==set(range(len(row)))
    for i,v in enumerate(row):
        assert legs[i][0]==next(w for w in graph[v] if w not in cut)
        assert legs[i][1] in (1,2,3)
    for v in set(graph)-cut:
        colours=[c for e,c in kept.items() if v in e]
        colours += [c for w,c in legs.values() if v==w]
        assert len(colours)==3 and set(colours)=={1,2,3}


def deficit(state):
    word=[state[1][i][1] for i in sorted(state[1])]
    counts=collections.Counter();cursor=0
    for colour in word:
        counts[cursor]+=1;cursor^=colour
    assert cursor==0
    return min(counts[c] for c in (1,2,3))


def progress_within(state,bound):
    before=deficit(state);seen={statekey(state)};queue=collections.deque([(state,0)])
    while queue:
        current,depth=queue.popleft()
        if depth==bound:continue
        for changed,action in actions(current):
            key=statekey(changed)
            if key in seen:continue
            seen.add(key)
            if deficit(changed)<before:return True,len(seen)
            queue.append((changed,depth+1))
    return False,len(seen)


def replay():
    inputs=HERE/'stopped-row-repair-inputs.json'
    fixture=HERE/'alternating-lobe-fixtures.json'
    specification=json.loads(inputs.read_text())
    sources={raw['id']:raw for raw in json.loads(fixture.read_text())['maps']}
    results=[]
    for case in specification['cases']:
        raw=sources[case['map']]
        graph,alpha,rho,faces=data(raw['rotation'])
        row=case['row'];shift=case['shift']
        occurrence=next(o for o in inspect(raw) if o['row']==row)
        small,left,right,rotation,geometry=small_map(graph,rho,row,shift)
        assert geometry['simple_cubic'] and geometry['connected']
        assert not geometry['bridges'] and geometry['euler']==2
        colouring={(u,v):c for u,v,c in case['smaller_colouring']}
        assert proper(small,colouring)
        state=open_state(graph,row,colouring,left,right,shift)
        history=case.get('preparation_history',[])
        for selected in history:
            state=next(changed for changed,action in actions(state) if action==selected)
            validate_open(graph,row,state)
        if history:
            assert state[0]=={(u,v):c for u,v,c in case['retained_colouring']}
            assert state[1]=={i:(v,c) for i,v,c in case['retained_ports']}
        validate_open(graph,row,state)
        result=dict(kind=case['kind'],map=raw['id'],vertices=len(graph),width=len(row)//2,
            shift=shift,geometry=geometry,pentagonal_ports=occurrence['pentagonal_ports'],
            chords=occurrence['chord_pairs'],failed_bound=case['failed_bound'],
            initial_deficit=deficit(state))
        if case['kind']=='total_repair_bound':
            no_lift,no_history,states=repair(graph,row,state,
                maxdepth=case['failed_bound'],maxstates=200000)
            assert no_lift is None and states<=200000
            fixed,path,next_states=repair(graph,row,state,
                maxdepth=case['repaired_by'],maxstates=200000)
            assert fixed is not None and len(path)==case['repaired_by']
            validate_open(graph,row,fixed)
            assert reconstruct(graph,row,fixed) is not None
            result.update(exhaustive_failed_bound_states=states,
                shortest_repair_length=len(path),repair_history=path,
                successful_search_states=next_states)
        else:
            decreased,states=progress_within(state,case['failed_bound'])
            assert not decreased
            fixed,path,next_states=repair(graph,row,state,maxdepth=8,maxstates=200000)
            assert fixed is not None
            validate_open(graph,row,fixed)
            assert reconstruct(graph,row,fixed) is not None
            result.update(exhaustive_no_progress_states=states,
                preparation_history=history,subsequent_repair_history=path,
                subsequent_repair_length=len(path))
        results.append(result)
    programs=[Path(__file__),HERE/'alternating_cycle_probe.py',HERE/'alternating_lobe_probe.py',
        HERE/'pentagonal_collar_boundary_probe.py',HERE/'pentagonal_stop_probe.py']
    return dict(evidence='Independent finite component-orbit checks; no Lean source occurrence certificate or universal repair theorem.',
        cases=results,closed_components_included=True,
        boundary_components_recomputed_after_every_switch=True,
        source_sha256={p.name:hashlib.sha256(p.read_bytes()).hexdigest()
            for p in [inputs,fixture]+programs})


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args()
    protected={p.resolve() for p in [Path(__file__),HERE/'stopped-row-repair-inputs.json',
        HERE/'alternating-lobe-fixtures.json']}
    if args.output.resolve() in protected:parser.error('Output must not overwrite the program or inputs.')
    if not __debug__:raise SystemExit('Run without Python optimization: assertions are replay checks.')
    report=replay();args.output.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report['cases']))


if __name__=='__main__':main()
