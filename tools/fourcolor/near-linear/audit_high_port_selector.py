#!/usr/bin/env python3
"""Test useful preparation in the surviving high-port strip branch.

Three legal exterior flips preserve the exact D0099 core and give port
eight degree seven. Exhaust every exterior colouring modulo global palette
renaming, with physical corner preparation and actual component unions.
Compare one-round repair, a static complementary batch, and a sequential
revision that rereads the components. Retain literal witnesses for the
obstructions and the successful revision; export no strategy table.
"""

import argparse
import ast
from collections import defaultdict
from functools import lru_cache
from hashlib import sha256
from itertools import groupby
import json
from pathlib import Path
import re
import time

from audit_actual_fibre_supply import (
    FIXTURE, FIXTURE_SHA256, SOURCE_SHA256, normalized_colourings, physical_steps, rows,
)
from audit_boundary_observation import proper, components
from audit_diamond_sources import require
from audit_five_triangle_collapse import graph
from audit_independent_repair import complete_patch
from audit_joint_prefix_supply import canonical, flipped_faces
from audit_odd_mesh import cycle_census
from probe_flat_pairs import geometry


def verify(here):
    start=time.monotonic()
    root=here.parents[2]
    raw=(root/FIXTURE).read_bytes()
    require(sha256(raw).hexdigest()==FIXTURE_SHA256, 'Fixture pin changed')
    source_raw=(here/'D0099.conf').read_bytes()
    require(sha256(source_raw).hexdigest()==SOURCE_SHA256, 'Source pin changed')
    original=rows(raw.decode(), 'star')
    ordered=ast.literal_eval(re.search(r'^def star[^\n]* := !(.+)$',raw.decode(),re.M)[1])
    faces=set()
    for u,row in enumerate(ordered):
        for v in row:
            w=ordered[v][(ordered[v].index(u)+1)%len(ordered[v])]
            require(ordered[w][(ordered[w].index(v)+1)%len(ordered[w])]==u, 'Original face did not close')
            f=(u,v,w)
            faces.add(min(f,f[1:]+f[:1],f[2:]+f[:2]))
    faces=sorted(faces)
    flips=[{'removed':[9,17],'inserted':[16,10]},
           {'removed':[9,16],'inserted':[23,10]},
           {'removed':[7,23],'inserted':[11,8]}]
    for move in flips:
        darts,ns,_,_=geometry(faces)
        u,v=move['removed'];c,d=move['inserted']
        require({darts[u,v][1],darts[v,u][1]}=={c,d} and d not in ns[c], 'Illegal exterior flip')
        faces=flipped_faces(faces,(u,v),(c,d))
    _,ns,_,_=geometry(faces)
    ambient=tuple(frozenset(ns[v]) for v in range(39))
    require(all(ambient[v]==original[v] for v in range(31,39)), 'A source core star changed')
    require(all(ambient[v]==original[v] for v in (0,1,4)), 'A retained corner star changed')
    require(len(ambient[8])==7, 'Fixture did not enter the surviving port-degree branch')
    census=cycle_census(faces)
    require(census['obstructing_cycles']==0, 'Fixture has a forbidden short-cycle obstruction')
    fixture={'geometry':census}
    exterior=tuple(adj & set(range(31)) for adj in ambient[:31])
    ring,source=graph(source_raw)
    read = lambda v: v if v < ring else v + 20
    require(all(ambient[read(v)] == {read(w) for w in source[v]}
                for v in range(ring,len(source))), 'Decoded source core differs')
    high_fixture='lean/fourcolor-classical/MettapediaFourColor/StripHighPortExample.lean'
    high_raw=(root/high_fixture).read_bytes()
    require(rows(high_raw.decode(),'star')==ambient, 'Lean high-port sphere differs')
    require(rows(high_raw.decode(),'neighbours')==exterior, 'Lean induced exterior differs')
    require(exterior[1]=={0,2,15} and exterior[4]=={3,5,24}, 'Corner preparation domain changed')
    corners=(1,4); retained=tuple(v for v in range(31) if v not in corners)
    observed=tuple(v for v in range(11) if v not in corners)+(15,24)
    observed_mask=sum(1<<v for v in observed)
    states,nodes=normalized_colourings(exterior)
    print('enumerated',len(states),nodes,'seconds',time.monotonic()-start,flush=True)
    @lru_cache(None)
    def extends(boundary): return complete_patch(source,boundary) is not None
    groups=defaultdict(list);seeds=set();seed_state={}
    def key(c): return canonical(bytes(c[v] for v in retained))
    for c in sorted(states):
        k=key(c);groups[k].append(c)
        if extends(canonical(c[:ring])):
            seeds.add(k); seed_state.setdefault(k,c)
    print('fibres',len(groups),'directly supplied',len(seeds),'boundary tests',extends.cache_info(),flush=True)
    # Every fibre is precisely the permitted local corner preparations, modulo
    # a global palette observation. Full source extension depends only on the
    # observed ports and the two retained parents, so a boundary-silent component
    # cannot turn a bad fibre into a direct-extension fibre in one query.
    def query_steps(c):
        for pair,steps in groupby(physical_steps(exterior,c),lambda row:row[1][:2]):
            blocks=[command[2] for out,command in steps if command[2]&observed_mask]
            supports=[0]
            for block in blocks: supports += [s|block for s in supports]
            a,b=pair
            for support in supports[1:]:
                out=bytearray(c); bits=support
                while bits:
                    bit=bits&-bits; bits-=bit;out[bit.bit_length()-1]^=a^b
                yield bytes(out),(a,b,support)
    first=set(seeds);failed=[];choice={};query_count=0
    for i,(k,colours) in enumerate(sorted(groups.items())):
        if k in seeds: continue
        hit=None
        for c in colours:
            for out,command in query_steps(c):
                query_count+=1
                target=key(out)
                if target in seeds:
                    hit=(c,out,command,target);break
            if hit:break
        if hit:first.add(k);choice[k]=hit
        else:failed.append(k)
        if i%2000==0:print('one-query',i,'failed',len(failed),'queries',query_count,'seconds',time.monotonic()-start,flush=True)
    print('one-query failures',len(failed),'fibres',len(groups),flush=True)
    second=set(first);second_choice={};unresolved=[]
    for k in failed:
        hit=None
        for c in groups[k]:
            for out,command in physical_steps(exterior,c):
                target=key(out)
                if target in first:
                    hit=(c,out,command,target);break
            if hit:break
        if hit:second.add(k);second_choice[k]=hit
        else:unresolved.append(k)
    print('two-round failures',len(unresolved),flush=True)
    # Cross-check one genuine obstruction to one-query success, then give an
    # explicit revised repair when found. The finite query list is exhaustive
    # for the one-query test, and no source strategy table is exported.
    def literal_step(c,command):
        a,b,support=command; vertices=[v for v in range(31) if support>>v&1]
        parts=components(dict(enumerate(exterior)),dict(enumerate(c)),(a,b))
        assert all(not(set(part)&set(vertices)) or set(part)<=set(vertices) for part in parts)
        assert set(vertices)<=set().union(*parts)
        out=bytes(c[v]^(a^b) if v in vertices else c[v] for v in range(31))
        proper(dict(enumerate(exterior)),dict(enumerate(out)))
        return out,{'pair':[a,b],'support':vertices}
    def align(target,current):
        mapping={}
        for v in retained:
            if target[v] in mapping: assert mapping[target[v]]==current[v]
            mapping[target[v]]=current[v]
        assert len(set(mapping.values()))==len(mapping)
        for a,b in zip(sorted(set(range(4))-set(mapping)),sorted(set(range(4))-set(mapping.values()))):
            mapping[a]=b
        out=bytes(mapping[a] for a in target)
        assert all(out[v]==current[v] for v in retained)
        return out,mapping

    def prepare(current,target):
        assert all(current[v]==target[v] for v in retained)
        history=[]
        for v in corners:
            if current[v]!=target[v]:
                current,step=literal_step(current,(current[v],target[v],1<<v))
                step['kind']='corner';history.append(step)
        assert current==target
        return current,history
    sample=None
    if failed:
        k=failed[0]; c=groups[k][0]
        preparations=[align(t,c)[0] for t in groups[k]]
        for t in preparations: prepare(c,t)
        sample={'initial':list(c),'corner_preparations':[list(t) for t in preparations],
                'prepared_colourings':len(preparations),'two_round_repair_found':k in second_choice}
        if k in second_choice:
            prepared,out,cmd,k1=second_choice[k]
            prepared,mapping=align(prepared,c)
            current,history=prepare(c,prepared)
            current,h1=literal_step(current,(mapping[cmd[0]],mapping[cmd[1]],cmd[2]))
            h1['kind']='query';history.append(h1)
            if k1 in seeds:
                final,_=align(seed_state[k1],current)
            else:
                prepared2,out2,cmd2,k2=choice[k1]
                prepared2,mapping2=align(prepared2,current)
                current,h=prepare(current,prepared2);history.extend(h)
                current,h2=literal_step(current,(mapping2[cmd2[0]],mapping2[cmd2[1]],cmd2[2]))
                h2['kind']='query';history.append(h2)
                final,_=align(seed_state[k2],current)
            current,h=prepare(current,final);history.extend(h)
            patch=complete_patch(source,tuple(current[:ring])); assert patch is not None
            proper(dict(enumerate(ambient)),dict(enumerate(list(current)+patch[ring:])))
            sample.update(history=history,final_exterior=list(current),full_colouring=list(current)+patch[ring:])
    # A second revision: two complementary-palette union queries chosen in the
    # same prepared colouring. Their active graphs are unaffected by each other.
    matchings=(((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2)))
    parallel=[];parallel_failed=[];parallel_choice={};parallel_queries=0
    for k in failed:
        hit=None
        for c in groups[k]:
            blocks={pair:[cmd[2] for out,cmd in steps if cmd[2]&observed_mask]
                    for pair,steps in groupby(physical_steps(exterior,c),lambda row:row[1][:2])}
            for p,q in matchings:
                def unions(pair):
                    options=[0]
                    for block in blocks[pair]: options += [s|block for s in options]
                    return options
                for sp in unions(p):
                    for sq in unions(q):
                        if not(sp or sq):continue
                        assert not sp&sq
                        out=bytearray(c)
                        for pair,support in ((p,sp),(q,sq)):
                            bits=support
                            while bits:
                                bit=bits&-bits;bits-=bit;out[bit.bit_length()-1]^=pair[0]^pair[1]
                        parallel_queries+=1
                        if key(out) in seeds:
                            hit=(c,bytes(out),p,sp,q,sq);break
                    if hit:break
                if hit:break
            if hit:break
        if hit:parallel.append(k);parallel_choice[k]=hit
        else:parallel_failed.append(k)
    print('complementary-query failures',len(parallel_failed),flush=True)
    parallel_sample=None
    if parallel:
        k=parallel[0];initial=groups[k][0]
        c,out,p,sp,q,sq=parallel_choice[k]
        c,mapping=align(c,initial)
        current,history=prepare(initial,c)
        for pair,support in ((p,sp),(q,sq)):
            if support:
                current,step=literal_step(current,(mapping[pair[0]],mapping[pair[1]],support))
                step['kind']='complementary_query';history.append(step)
        final,_=align(seed_state[key(current)],current)
        current,h=prepare(current,final);history.extend(h)
        patch=complete_patch(source,tuple(current[:ring]));assert patch is not None
        full=list(current)+patch[ring:]
        proper(dict(enumerate(ambient)),dict(enumerate(full)))
        parallel_sample={'initial':list(initial),'history':history,'final_exterior':list(current),'full_colouring':full}
    # Retain one failure of the static complementary square, and its
    # order-sensitive repair. This is an observation, not a global strategy.
    sequential_sample=None
    if parallel_failed:
        k=parallel_failed[0]; initial=groups[k][0]
        prepared,out,cmd,k1=second_choice[k]
        prepared,mapping=align(prepared,initial)
        current,history=prepare(initial,prepared)
        current,h1=literal_step(current,(mapping[cmd[0]],mapping[cmd[1]],cmd[2]))
        h1['kind']='first_query';history.append(h1)
        prepared2,out2,cmd2,k2=choice[k1]
        prepared2,mapping2=align(prepared2,current)
        current,h=prepare(current,prepared2);history.extend(h)
        current,h2=literal_step(current,(mapping2[cmd2[0]],mapping2[cmd2[1]],cmd2[2]))
        h2['kind']='reread_query';history.append(h2)
        final,_=align(seed_state[k2],current)
        current,h=prepare(current,final);history.extend(h)
        patch=complete_patch(source,tuple(current[:ring]));assert patch is not None
        full=list(current)+patch[ring:]
        proper(dict(enumerate(ambient)),dict(enumerate(full)))
        sequential_sample={'initial':list(initial),
            'corner_preparations':[list(align(t,initial)[0]) for t in groups[k]],
            'history':history,'final_exterior':list(current),'full_colouring':full,
            'initial_pair_components':{str(pair):[sorted(part) for part in components(dict(enumerate(exterior)),dict(enumerate(initial)),pair)]
                for matching in matchings for pair in matching}}

    report={'classification':'Bounded high-port selector test; not a uniform repair theorem',
        'fixture':FIXTURE,'fixture_sha256':FIXTURE_SHA256,
        'high_port_fixture':high_fixture,'high_port_fixture_sha256':sha256(high_raw).hexdigest(),
            'source_sha256':SOURCE_SHA256,'flips':flips,
            'verifier_sha256':sha256(Path(__file__).read_bytes()).hexdigest(),
            'corners':corners,'observed':observed,'port_eight_degree':len(ambient[8]),
            'geometry':fixture['geometry'],'normalised_exterior_colourings':len(states),
            'preparation_fibres':len(groups),'direct_extension_fibres':len(seeds),
            'one_query_fibres':len(first)-len(seeds),'one_query_failures':len(failed),
            'revised_single_then_union_fibres':len(second)-len(first),'revised_unresolved':len(unresolved),
            'one_query_count':query_count,'sample':sample,'strategy_table_bytes':0,
            'complementary_query_repairs':len(parallel),'complementary_query_failures':len(parallel_failed),
            'complementary_queries':parallel_queries,'complementary_sample':parallel_sample,
            'sequential_sample':sequential_sample,
            'seconds':time.monotonic()-start}
    require((len(states),len(groups),len(seeds),len(failed),len(parallel_failed),len(unresolved))==
            (49354,27982,8714,2521,939,0), 'Selector census changed')
    report['limits']=['One triangulated sphere, not arbitrary exteriors or a varying internal family.',
        'The port-degree, exact core-star and short-cycle guards are checked independently.',
        'No minimal-counterexample premise, flatness classification or occurrence supply is claimed.',
        'Corner preparation is used only at the two retained degree-three vertices.',
        'The first sequential round rereads all actual components, including boundary-silent ones.',
        'Two-round success on this fixture is not a uniform bound or a near-linear scheduling result.']
    return report


if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path)
    args=parser.parse_args()
    result=verify(Path(__file__).resolve().parent)
    if args.output:
        args.output.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k not in (
        'sample','complementary_sample','sequential_sample','geometry','limits')},indent=2))
