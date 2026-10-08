#!/usr/bin/env python3
"""Replay the D0099 boundary game without exporting a repair strategy.

The finite experiment uses current component partitions and the joint
noncrossing constraint for complementary pairs. Its recurrence remains a
program check. Separate Lean theorems interpret the geometry and physical
component choices; enumeration completeness and the recurrence are not
claimed to be kernel certified.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from hashlib import sha256
import json,sys,time

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from audit_five_triangle_collapse import graph
from audit_independent_repair import complete_patch
from audit_triangle_blocking import words

start=time.monotonic()
raw=(HERE/'D0099.conf').read_bytes()
source_sha=sha256(raw).hexdigest()
assert source_sha=='932265e50ca2493734dc03f20b4259d6506e968b6cbd8bc16b48f9f53083ae82'
ring,source=graph(raw)
assert (ring,len(source))==(11,19)
states=list(words(source,ring));ids={b:i for i,b in enumerate(states)}
pairs=list(combinations(range(4),2))
complements=[(0,5),(1,4),(2,3)]
ALL=(1<<ring)-1

def canon(b):
    mapping={};out=[]
    for c in b:
        if c not in mapping:mapping[c]=len(mapping)
        out.append(mapping[c])
    return tuple(out)

@lru_cache(None)
def gap_masks(S):
    positions=[i for i in range(ring) if S>>i&1]
    if len(positions)<2:return (ALL^S,)
    out=[]
    for i,j in zip(positions,positions[1:]+positions[:1]):
        if i<j:out.append(((1<<j)-1)^((1<<(i+1))-1))
        else:out.append((ALL^((1<<(i+1))-1))|((1<<j)-1))
    return tuple(out)

@lru_cache(None)
def blocks_cross(S,T):
    assert not S&T
    result=not any(T&gap==T for gap in gap_masks(S))
    # Independently read the circular alternations of the two blocks.
    labels=[bool(S>>i&1) for i in range(ring) if (S|T)>>i&1]
    turns=sum(a!=b for a,b in zip(labels,labels[1:]+labels[:1]))
    assert result==(turns>=4)
    return result

def noncrossing(blocks):
    return all(not blocks_cross(S,T) for S,T in combinations(blocks,2))

@lru_cache(None)
def partitions(n):
    if n==0:return ((),)
    out=[]
    def visit(word):
        if len(word)==n:
            # Use an ordinary linear order; the alternating-four criterion
            # is equivalent for this cyclic noncrossing partition.
            if not any(word[i]==word[k] and word[j]==word[l] and word[i]!=word[j]
                for i,j,k,l in combinations(range(n),4)):
                out.append(word)
            return
        for c in range(max(word,default=-1)+2):visit((*word,c))
    visit(())
    return tuple(out)

def profiles(b,a,c):
    active={i for i,x in enumerate(b) if x in (a,c)}
    runs=[]
    while active:
        root=min(active);todo=[root];run={root}
        while todo:
            v=todo.pop()
            for w in ((v-1)%ring,(v+1)%ring):
                if w in active and w not in run:run.add(w);todo.append(w)
        active-=run;runs.append(sum(1<<v for v in run))
    out=[]
    for partition in partitions(len(runs)):
        blocks=tuple(sum(run for run,k in zip(runs,partition) if k==label)
                     for label in range(max(partition,default=-1)+1))
        assert noncrossing(blocks)
        targets=set()
        for selected in range(1,1<<len(blocks)):
            S=sum(block for j,block in enumerate(blocks) if selected>>j&1)
            boundary=tuple((c if x==a else a) if S>>i&1 else x
                           for i,x in enumerate(b))
            nxt=canon(boundary)
            assert nxt in ids
            targets.add(ids[nxt])
        out.append((blocks,tuple(sorted(targets))))
    return tuple(out)

data=[];compatible=[];profile_count=0
for index,b in enumerate(states):
    ps=tuple(profiles(b,*pair) for pair in pairs)
    profile_count+=sum(len(p) for p in ps)
    relation=[]
    for p,q in complements:
        relation.append(tuple(sum(1<<j for j,(Q,_) in enumerate(ps[q])
            if noncrossing((*P,*Q))) for P,_ in ps[p]))
    data.append(ps);compatible.append(tuple(relation))
print('Built',len(states),'boundaries',profile_count,'pair partitions',
    'seconds',round(time.monotonic()-start,3),file=sys.stderr,flush=True)

rank=[0 if complete_patch(source,b) is not None else -1 for b in states]
hist=Counter(r for r in rank if r>=0)
rounds=[]
for stage in range(1,len(states)+1):
    wins=[];single=0;coupled=0
    for i,old in enumerate(rank):
        if old>=0:continue
        bad=[]
        for ps in data[i]:
            bad.append(sum(1<<j for j,(_,targets) in enumerate(ps)
                if not any(rank[t]>=0 for t in targets)))
        if any(x==0 for x in bad):
            wins.append(i);single+=1;continue
        for group,(p,q) in enumerate(complements):
            obstruction=bad[p]
            no_bundle=True
            while obstruction:
                bit=obstruction&-obstruction;obstruction^=bit
                if compatible[i][group][bit.bit_length()-1]&bad[q]:
                    no_bundle=False;break
            if no_bundle:
                wins.append(i);coupled+=1;break
    if not wins:break
    for i in wins:rank[i]=stage
    hist[stage]=len(wins)
    rounds.append({'stage':stage,'new':len(wins),'one_pair_forces':single,
                   'complementary_geometry_forces':coupled})
    print('Round',stage,'new',len(wins),'single',single,'coupled',coupled,
        'remaining',sum(r<0 for r in rank),'seconds',round(time.monotonic()-start,3),file=sys.stderr,flush=True)

remaining=[list(states[i]) for i,r in enumerate(rank) if r<0]
result={'classification':'INDEPENDENT_FINITE_GAME_CHECK; REPAIR RECURRENCE NOT KERNEL CERTIFIED',
    'source_sha256':source_sha,
    'candidate':'The D0099 proper boundary relation is attracted to genuine whole-source extension by actual same-pair component unions, using joint noncrossing constraints for complementary pairs.',
    'scope':'All palette-normalized proper source boundary words. Current same-pair component unions and joint complementary noncrossing are modelled. Separate Lean results prove these operations and constraints for ordered spherical collars and an actual D0099 exterior. Formal profile-enumeration completeness and the finite recurrence remain open. No elementary-switch cost, internally varying family or coverage supply is asserted.',
    'boundaries':len(states),'pair_partition_profiles':profile_count,'rank_histogram':dict(hist),
    'rounds':rounds,'unresolved':len(remaining),'unresolved_examples':remaining[:8],
    'new_strategy_table_bytes':0,
    'seconds':time.monotonic()-start,'cache':blocks_cross.cache_info()._asdict()}

print(json.dumps(result,indent=2))
