#!/usr/bin/env python3
"""Audit exact RSST strip rounds and finite joint boundary observations.

The original mathematics and software are due to Robertson, Sanders,
Seymour and Thomas. Sources are obtained separately and not redistributed.
The independent chromogram mirror follows Gonthier/Werner and Emery.

Finite suffix-language counts do not prove a uniform automaton. An exact
observer must respect every round; a sound overapproximation may clear
later. No uniform strip law or new coverage oracle is asserted here.
"""
import argparse
from collections import defaultdict
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import time

import numpy as np
from replay_capped_strip_dreducibility import (
    SOURCE_HASH, configuration, prepare_checker, proper_orbits)
from audit_capped_triangle_strip import geometry, map_iso
from configuration_map_isomorphism import records
from bounded_fan_geometry import colour_boundary, extend
from probe_diamond_kempe import PERMS, apply_perm, grammar, matches
from probe_strip_transfer_invariant import signature, matrix_good

if not __debug__:
    raise SystemExit('Run without Python optimization: assertions are audit checks.')


def instrument(source):
    source = prepare_checker(source)
    expected_tail = source.split('\nvoid\ntestmatch(',1)[1]
    marker = '\nmain(argc, argv)'
    helper = '''
static void save_live(long config, long round, char *live, long n) {
  char name[100]; FILE *out; long k;
  sprintf(name,"live_c%ld_i%ld.txt",config,round);
  out=fopen(name,"w");
  if (!out) exit(80);
  for(k=0;k<n;k++) if(live[k]) fprintf(out,"%ld\\n",k);
  if(fclose(out)) exit(81);
}
'''
    assert source.count(marker)==1
    source=source.replace(marker,helper+marker)
    declaration='   long ring, nlive, ncodes, i, nchar, count, power[17], contract[EDGES + 1];'
    source=source.replace(declaration,declaration+'\n   long round, more;')
    call='      nlive = findlive(live, ncodes, angle, power, graph[0][2]);'
    assert source.count(call)==1
    source=source.replace(call,call+'\n      round=0; save_live(count,round,live,ncodes);')
    old='''      do
\t testmatch(ring, real, power, live, nchar);
      /* computes {\\cal M}_{i+1} from {\\cal M}_i, updates the bits of "real" */
      while (updatelive(live, ncodes, &nlive));'''
    new='''      do {
         testmatch(ring, real, power, live, nchar);
         more=updatelive(live,ncodes,&nlive);
         save_live(count,++round,live,ncodes);
      } while(more);'''
    assert source.count(old)==1
    source=source.replace(old,new)
    assert source.split('\nvoid\ntestmatch(',1)[1]==expected_tail
    return source


def decode(r):
    codes=np.arange((3**(r-1)+1)//2,dtype=np.int64)
    left=codes.copy()
    digits=np.empty((len(codes),r),np.int8)
    for i in range(r):
        d=np.where(left%3==2,-1,left%3)
        digits[:,i]=d
        left=(left-d)//3
    assert not left.any()
    pw=3**np.arange(r,dtype=np.int64)
    weights=np.stack([(digits==d).astype(np.int64)@pw for d in (-1,1,0)],axis=1)
    counts=np.stack([(digits==d).sum(axis=1) for d in (-1,1,0)],axis=1)
    valid=(weights[:,0]<=weights[:,1])&(weights[:,1]<=weights[:,2])
    valid&=((counts%2)==(counts[:,[0]]%2)).all(axis=1)
    words=np.where(digits[valid]==-1,1,np.where(digits[valid]==1,2,3)).astype(np.int8)
    codes=codes[valid]
    assert len(codes)==proper_orbits(r)
    assert np.array_equal(encode(words),codes)
    assert not np.bitwise_xor.reduce(words,axis=1).any()
    # RSST digit i is the edge from the previous ring vertex to vertex i.
    # The graph observer uses the edge from vertex i to the next vertex.
    forward=np.roll(words,-1,axis=1)
    return codes,words,forward


def encode(words):
    a=np.asarray(words,dtype=np.int8)
    if a.ndim==1:a=a[None,:]
    pw=3**np.arange(a.shape[1],dtype=np.int64)
    weights=np.stack([(a==c).astype(np.int64)@pw for c in (1,2,3)],axis=1)
    weights.sort(axis=1)
    return weights[:,1]-weights[:,0]


def load_rounds(directory,ci,codes):
    paths=sorted(directory.glob(f'live_c{ci}_i*.txt'),
                 key=lambda p:int(p.stem.split('_i')[1]))
    assert paths
    out=[]
    for p in paths:
        values=np.fromstring(p.read_text(),dtype=np.int64,sep=' ')
        out.append(np.isin(codes,values))
    assert all(np.all(~b|a) for a,b in zip(out,out[1:]))
    return np.stack(out,axis=1)


def canon_rows(a):
    # Shared S3 action on the entire observation, including both windows.
    out=np.full(a.shape,9,np.int8)
    for p in PERMS:
        b=np.asarray(p,dtype=np.int8)[a-1]
        undecided=np.ones(len(a),bool)
        smaller=np.zeros(len(a),bool)
        for j in range(a.shape[1]):
            smaller|=undecided&(b[:,j]<out[:,j])
            undecided&=b[:,j]==out[:,j]
        out[smaller]=b[smaller]
    return out


def cap_apices(g):
    r=len(g['ring']);out=[]
    for v in g['core']:
        if len(g['adjacency'][v])==5:
            candidates=[w for w in g['adjacency'][v] if w<r and
                        len(g['adjacency'][w]&set(g['core']))==1]
            assert len(candidates)==1
            out.append(candidates[0])
    assert len(out)==2
    return out


def local_windows(forward,apices,live):
    r=forward.shape[1];reports=[]
    for width in (1,2,3):
        indices=sorted({(a+k)%r for a in apices for k in range(-width,width)})
        obs=canon_rows(forward[:,indices])
        _,inverse=np.unique(obs,axis=0,return_inverse=True)
        low=np.ones((inverse.max()+1,live.shape[1]),bool)
        high=np.zeros_like(low)
        np.logical_and.at(low,inverse,live)
        np.logical_or.at(high,inverse,live)
        conflicts=np.sum(low!=high,axis=0)
        reports.append(dict(half_width=width,observed_edges=len(indices),
                            mixed_classes_by_round=conflicts.tolist()))
    return reports


def crosscheck_python(g,codes,cword,forward,live):
    r=len(g['ring'])
    initial=[]
    for word in forward:
        initial.append(extend(g,colour_boundary(g['ring'],tuple(map(int,word)))) is None)
    assert np.array_equal(initial,live[:,0]),'C decoding disagrees with actual graph search'
    bad={apply_perm(tuple(map(int,w)),p) for w in forward[live[:,0]] for p in PERMS}
    grams=[matches(s) for s in grammar(r)]
    for k in range(1,live.shape[1]):
        retained=set()
        for orbit in grams:
            if orbit<=bad:retained.update(orbit)
        bad={w for w in retained if all(apply_perm(w,p) in retained for p in PERMS)}
        # C edges differ from forward edges by a right rotation of one.
        actual=set(map(int,encode(np.array([w[-1:]+w[:-1] for w in bad],np.int8)))) if bad else set()
        assert actual==set(map(int,codes[live[:,k]])),f'closure mismatch at round{k}'
    wrong=sum((extend(g,colour_boundary(g['ring'],tuple(map(int,w)))) is None)!=bool(b)
              for w,b in zip(cword,live[:,0]))
    if r in (9,10):assert wrong>0
    return dict(independent_graph_initial=True,independent_chromogram_all_rounds=True,
                balanced_grammars=len(grams),unshifted_edge_negative_control_mismatches=wrong)


def compare_dumps(g,codes,forward,live,ci,comparison):
    other=records((comparison/'zig.conf').read_text())[ci]
    iso=map_iso(g,other)
    assert iso is not None
    image=np.array(iso['vertex_map'][:len(g['ring'])])-1
    r=len(image)
    fields=np.zeros((len(codes),r),np.int8)
    fields[:,1:]=np.bitwise_xor.accumulate(forward[:,:-1],axis=1)
    mapped=np.empty_like(fields);mapped[:,image]=fields
    other_words=mapped^np.roll(mapped,1,axis=1)
    other_codes=encode(other_words)
    other_live=load_rounds(comparison,ci,other_codes)
    assert np.array_equal(other_live,live)
    return dict(all_rounds_equal=True,ordered_ring_isomorphism=iso,
                compared_orbits=len(codes),rounds=live.shape[1])


def observation_exactness(turns,g,codes,forward,live):
    matrix_groups=defaultdict(list)
    literal_list_groups=defaultdict(list)
    for i,w in enumerate(forward):
        field=colour_boundary(g['ring'],tuple(map(int,w)))
        lists=tuple(sum(1<<c for c in set(range(4))-
                    {field[x] for x in g['adjacency'][v] if x<len(w)}) for v in g['core'])
        obs=signature(turns,lists,2)
        assert matrix_good(obs,2)==(not live[i,0])
        matrix_groups[obs].append(i)
        literal_list_groups[lists].append(i)

    def check(groups):
        mixed=[0]*live.shape[1];witness=None
        for obs,indices in groups.items():
            view=live[indices]
            rounds=np.where(view.any(axis=0)!=view.all(axis=0))[0]
            for k in rounds:mixed[int(k)]+=1
            if len(rounds):
                k=int(rounds[0])
                a=next(i for i in indices if live[i,k])
                b=next(i for i in indices if not live[i,k])
                if witness is None or (k,int(codes[a]),int(codes[b]))<(
                        witness['round'],witness['live_code'],witness['dead_code']):
                    witness=dict(round=k,live_code=int(codes[a]),dead_code=int(codes[b]),
                                 live_forward_word=forward[a].tolist(),
                                 dead_forward_word=forward[b].tolist(),
                                 observation=[str(x) for x in obs],
                                 live_survival=live[a].tolist(),dead_survival=live[b].tolist())
        return dict(exact=not any(mixed),classes=len(groups),
                    mixed_classes_by_round=mixed,witness=witness)
    return dict(costed_matrix=check(matrix_groups),literal_ordered_lists=check(literal_list_groups),
                scope='Failure of exact observation does not refute sound widening. Identical lists also have identical transfer responses at every cost cutoff.')


def restricted_matching_negative_control(forward,live):
    """Omitting enemy matching choices may incorrectly make repair appear to win."""
    bad={apply_perm(tuple(map(int,w)),p) for w in forward[live[:,0]] for p in PERMS}
    def height(s):
        depth=maximum=0
        for c in s:
            if c=='[':depth+=1;maximum=max(depth,maximum)
            elif c in '01':depth-=1
        assert depth==0
        return maximum
    orbits=[matches(s) for s in grammar(forward.shape[1]) if height(s)<=1]
    levels=[len(bad)]
    while bad:
        retained=set()
        for orbit in orbits:
            if orbit<=bad:retained.update(orbit)
        nxt={w for w in retained if all(apply_perm(w,p) in retained for p in PERMS)}
        levels.append(len(nxt))
        if nxt==bad:break
        bad=nxt
    assert not bad and live[:,-1].any()
    return dict(restricted_full_word_levels=levels,full_D_final_orbits=int(live[:,-1].sum()),
                false_positive_if_used_as_D_test=True,
                reason='Restricted grammars remove defender choices. Clearing their UNDERapproximation cannot prove full D-reducibility.')


def two_track_counts(g,forward,live):
    r=forward.shape[1];a,b=cap_apices(g)
    top=[];i=a
    while i!=b:top.append(i);i=(i+1)%r
    bottom=[];i=a
    while i!=b:i=(i-1)%r;bottom.append(i)
    assert sorted(top+bottom)==list(range(r))
    # Start both tracks at the first cap. Pair edges equidistant from that cap.
    order=[];columns=[]
    for j in range(max(len(top),len(bottom))):
        column=[]
        if j<len(top):column.append(top[j])
        if j<len(bottom):column.append(bottom[j])
        order+=column;columns.append(len(column))
    weights=3**np.arange(r-1,-1,-1,dtype=np.int64)
    index=[];orbit=[]
    for p in PERMS:
        perm=np.asarray(p,dtype=np.int8)[forward[:,order]-1]
        index.append((perm-1).astype(np.int64)@weights)
        orbit.append(np.arange(len(forward)))
    index=np.concatenate(index);orbit=np.concatenate(orbit)
    # INVALID=0, physically proper and eliminated=1, still-live=2.
    # This keeps invalid suffixes separate and includes one shared palette.
    cuts=[0];total=0
    for c in columns:total+=c;cuts.append(total)
    result=[]
    for k in range(live.shape[1]):
        language=np.zeros(3**r,np.int8)
        language[index]=1+live[orbit,k]
        assert np.count_nonzero(language)==(3**r+(-3 if r%2 else 3))//4
        counts=[0]*len(cuts)
        state=language
        counts[-1]=len(np.unique(state))
        for j in reversed(range(len(columns))):
            table=state.reshape(-1,3**columns[j])
            rows,state=np.unique(table,axis=0,return_inverse=True)
            counts[j]=len(rows)
        if r<=9:
            direct=[len(np.unique(language.reshape(3**cut,3**(r-cut)),axis=0))
                    for cut in cuts]
            assert direct==counts
        result.append(counts)
    return dict(track_lengths=[len(top),len(bottom)],column_edge_counts=columns,
                edge_order=order,prefix_columns=list(range(len(cuts))),
                classes_by_round=result,
                scope='Fixed finite length; suffix labels INVALID, eliminated, live. Not a uniform automaton.')


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source',type=Path,required=True,
                        help='Separately obtained original RSST reduce.c')
    parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--max-triangles',type=int,default=8,choices=range(3,9))
    parser.add_argument('--comparison-dumps',type=Path,
                        help='Optional independent zig.conf and four sets of live_c*_i*.txt')
    parser.add_argument('--reuse',action='store_true',help='Verify and reuse saved instrumented rounds')
    args=parser.parse_args();out=args.output.resolve();out.mkdir(parents=True,exist_ok=True)
    if not args.reuse and any(out.iterdir()):
        parser.error('Output contains files; use --reuse or a new directory.')
    start=time.monotonic();turns=['']+['LRLRLR'[:j] for j in range(1,args.max_triangles-1)]
    source=args.source.read_bytes();assert sha256(source).hexdigest()==SOURCE_HASH
    patched=instrument(source.decode())
    data='\n'.join(configuration(w)[1] for w in turns)+'\n\n'
    identity=dict(source_sha256=SOURCE_HASH,
                  patched_source_sha256=sha256(patched.encode()).hexdigest(),
                  input_sha256=sha256(data.encode()).hexdigest())
    if not args.reuse:
        (out/'reduce_rounds.c').write_text(patched)
        (out/'zig.conf').write_text(data)
        subprocess.run(['gcc','-O2','-std=gnu89','-w','-o','reduce_rounds','reduce_rounds.c'],cwd=out,check=True)
        with (out/'checker.out').open('w') as f:
            subprocess.run([str(out/'reduce_rounds'),'zig.conf'],cwd=out,stdout=f,
                           stderr=subprocess.STDOUT,check=True)
        snapshots={p.name:sha256(p.read_bytes()).hexdigest() for p in out.glob('live_c*_i*.txt')}
        (out/'replay.json').write_text(json.dumps(dict(**identity,snapshots=snapshots),indent=2)+'\n')
    else:
        previous=json.loads((out/'replay.json').read_text())
        assert all(previous[k]==v for k,v in identity.items())
        for name,digest in previous['snapshots'].items():
            assert sha256((out/name).read_bytes()).hexdigest()==digest
    reports=[]
    for ci,w in enumerate(turns):
        g=geometry(w);r=len(g['ring']);codes,cword,forward=decode(r)
        live=load_rounds(out,ci,codes)
        if w:
            assert not live[:,-1].any()
        else:
            assert live[:,-1].sum()==154
        report=dict(turns=w,triangles=len(w)+2,ring=r,proper_orbits=len(codes),
                    live_orbits_by_round=live.sum(axis=0).tolist(),
                    cap_windows=local_windows(forward,cap_apices(g),live))
        if r<=10:report['independent_python']=crosscheck_python(g,codes,cword,forward,live)
        if args.comparison_dumps and 1<=ci<=4:
            report['dump_comparison']=compare_dumps(g,codes,forward,live,ci-1,args.comparison_dumps)
        if r<=10:report['observation_exactness']=observation_exactness(w,g,codes,forward,live)
        if not w:report['restricted_matching_control']=restricted_matching_negative_control(forward,live)
        report['two_track']=two_track_counts(g,forward,live)
        reports.append(report)
        (out/f'audit_t{len(w)+2}.json').write_text(json.dumps(report,indent=2)+'\n')
        print(json.dumps(dict(turns=w,ring=r,live_orbits=report['live_orbits_by_round'],
                             maximum_suffix_classes=max(map(max,report['two_track']['classes_by_round'])))),flush=True)
    result=dict(status='PROGRAM_EVIDENCE_ONLY',**identity,
                records=reports,seconds=round(time.monotonic()-start,3),
                new_oracles=0,certificates_removed=0)
    (out/'results.json').write_text(json.dumps(result,indent=2)+'\n')


if __name__=='__main__':main()
