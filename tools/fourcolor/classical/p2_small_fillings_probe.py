#!/usr/bin/env python3
"""Small planar fillings and the limits of six-port count information.

All supports retain the full ordered boundary word. An independent direct
Tait-star enumeration checks the connected fillings. A 28-term integral
model satisfies the signed noncrossing identities of Dvorak and Lidicky,
Coloring count cones of planar graphs, arXiv:1907.04066v2, Section 2.
It has positive mass on every tested filling and zero mass on the P2 rim.

This is a finite program obstruction to these stated information tests.
It is not a trapped physical class, a P2 refutation, a Lean theorem, or an
impossibility theorem about general compositional proofs.
"""
import itertools as it
import json
import argparse
import hashlib
from collections import Counter
from pathlib import Path
from check_fullerene_l0_contract import words

old,rim=words()
universe=list(it.product((1,2,3),repeat=6))

def edge(a,b): return tuple(sorted((a,b)))

def triangulations(vertices):
    """All edge sets triangulating an ordered polygon, including its sides."""
    if len(vertices)==2: return {frozenset([edge(*vertices)])}
    if len(vertices)<2: return {frozenset()}
    result=set()
    for i in range(1,len(vertices)-1):
        for a in triangulations(vertices[:i+1]):
            for b in triangulations(vertices[i:]):
                result.add(a|b|frozenset([edge(vertices[0],vertices[-1]),
                                        edge(vertices[0],vertices[i]),
                                        edge(vertices[i],vertices[-1])]))
    return result

def boundary_vertices(w):
    v=[0]
    for c in w: v.append(v[-1]^c)
    if v[-1]!=0: return None
    return v[:6]

def relation(diags,center=None):
    result=set()
    for w in universe:
        v=boundary_vertices(w)
        if v is None or any(v[a]==v[b] for a,b in diags): continue
        if center is not None and not set(range(4))-{v[a] for a in center}: continue
        result.add(w)
    return result

fillings=[]
trees=triangulations(tuple(range(6)))
assert len(trees)==14
for t in sorted(trees,key=lambda t:sorted(t)):
    assert len(t)==9
    fillings.append(('tree4',list(sorted(t)),None,relation(t)))

for k in [3,4,5,6]:
    for center in it.combinations(range(6),k):
        arcs=[]
        for a,b in zip(center,center[1:]+center[:1]):
            arc=[a]
            while arc[-1]!=b: arc.append((arc[-1]+1)%6)
            arcs.append(triangulations(tuple(arc)))
        for outer in it.product(*arcs):
            edges=frozenset().union(*outer)
            assert len(edges)+k==12
            fillings.append((f'one_cycle6_length{k}',list(sorted(edges)),center,
                             relation(edges,center)))

def noncrossing_pairings(vs):
    if not vs: return [()]
    out=[]
    for j in range(1,len(vs),2):
        for a in noncrossing_pairings(vs[1:j]):
            for b in noncrossing_pairings(vs[j+1:]):
                out.append(((vs[0],vs[j]),)+a+b)
    return out

pairings=noncrossing_pairings(tuple(range(6)))
assert len(pairings)==5
for pairs in pairings:
    rel={w for w in universe if all(w[a]==w[b] for a,b in pairs)}
    fillings.append(('three_wires0',pairs,None,rel))

for start in range(3):
    a=[(start+i)%6 for i in range(3)]
    b=[(start+3+i)%6 for i in range(3)]
    rel={w for w in universe if len({w[i] for i in a})==3 and len({w[i] for i in b})==3}
    fillings.append(('two_disjoint_stars2',(a,b),None,rel))

# A six-port disc made of a wire and either one edge or one square.
quad=[]
for w in it.product((1,2,3),repeat=4):
    cycle=[]
    for s in (1,2,3):
        v=s;ok=True
        for c in w:
            v^=c
            if not v:ok=False;break
        if ok and v==s: cycle.append(s)
    if cycle: quad.append(w)
assert len(quad)==15
for start in range(6):
    pair=(start,(start+1)%6)
    rest=[(start+2+i)%6 for i in range(4)]
    for pairing in [((0,1),(2,3)),((0,3),(1,2))]:
        rel={w for w in universe if w[pair[0]]==w[pair[1]] and
             w[rest[pairing[0][0]]]!=w[rest[pairing[0][1]]] and
             w[rest[pairing[1][0]]]!=w[rest[pairing[1][1]]] and
             (w[rest[pairing[0][0]]]^w[rest[pairing[0][1]]])==
             (w[rest[pairing[1][0]]]^w[rest[pairing[1][1]]])}
        fillings.append(('edge2_plus_wire',(pair,rest,pairing),None,rel))
    rel={w for w in universe if w[pair[0]]==w[pair[1]] and tuple(w[i] for i in rest) in quad}
    fillings.append(('square4_plus_wire',(pair,rest),None,rel))


def direct(edges,center):
    edges={tuple(sorted(e)) for e in edges}
    nv=6
    if center is not None:
        edges.update((a,6) for a in center);nv=7
    faces=[t for t in it.combinations(range(nv),3)
           if all(tuple(sorted(e)) in edges for e in it.combinations(t,2))]
    if center is not None and len(center)==3: faces.remove(tuple(center))
    assert len(faces)==(4 if center is None else 6)
    ports=[tuple(sorted((p,(p+1)%6))) for p in range(6)]
    interior=sorted(edges-set(ports))
    stars=[]
    for t in faces:
        es={tuple(sorted(e)) for e in it.combinations(t,2)}
        stars.append(([interior.index(e) for e in es if e in interior],
                      [ports.index(e) for e in es if e in ports]))
    assert sorted(p for _,ps in stars for p in ps)==list(range(6))
    assert all(sum(i in es for es,_ in stars)==2 for i in range(len(interior)))
    words=set()
    for colors in it.product((1,2,3),repeat=len(interior)):
        allowed=[]
        for es,ps in stars:
            used={colors[e] for e in es}
            if len(used)!=len(es):break
            allowed.append((ps,list(it.permutations({1,2,3}-used))))
        else:
            for choices in it.product(*(cs for _,cs in allowed)):
                w=[0]*6
                for (ps,_),cs in zip(allowed,choices):
                    for p,c in zip(ps,cs):w[p]=c
                assert all(w)
                words.add(tuple(w))
    return words


SIGNATURES = [[[[0, 1, False]], 1], [[[0, 2, False]], 1], [[[1, 5, False]], 1], [[[2, 4, False]], 1], [[[2, 5, False]], 2], [[[3, 4, False]], 1], [[[3, 5, False]], 1], [[[0, 1, True], [2, 3, True]], 1], [[[0, 4, False], [1, 2, False]], 1], [[[0, 1, False], [2, 5, False]], 1], [[[0, 1, False], [3, 4, False]], 1], [[[0, 1, True], [3, 4, True]], 1], [[[0, 4, False], [1, 3, False]], 1], [[[0, 5, False], [1, 3, False]], 1], [[[0, 1, True], [4, 5, True]], 1], [[[0, 4, False], [2, 3, False]], 1], [[[0, 2, True], [3, 5, True]], 1], [[[0, 2, True], [4, 5, True]], 1], [[[0, 5, True], [2, 4, True]], 1], [[[0, 5, True], [3, 4, True]], 1], [[[1, 2, True], [3, 4, True]], 1], [[[1, 2, True], [3, 5, True]], 1], [[[1, 5, True], [2, 3, True]], 1], [[[1, 5, True], [2, 4, True]], 1], [[[1, 3, False], [4, 5, False]], 1], [[[2, 5, False], [3, 4, False]], 1], [[[0, 1, False], [2, 3, True], [4, 5, True]], 1], [[[0, 5, True], [1, 2, True], [3, 4, False]], 1]]


def valid_signature(signature):
    endpoints = [p for a,b,_ in signature for p in (a,b)]
    return (len(set(endpoints)) == len(endpoints) and
            all(0 <= a < b < 6 for a,b,_ in signature) and
            all(not (a < c < b < d or c < a < d < b)
                for (a,b,_),(c,d,_) in it.combinations(signature,2)))


def signature_sum(w, omitted):
    result=0
    for signature,coefficient in SIGNATURES:
        endpoints={p for a,b,_ in signature for p in (a,b)}
        if (all((w[p] != omitted) == (p in endpoints) for p in range(6)) and
                all((w[a] != w[b]) == different for a,b,different in signature)):
            result += coefficient
    return result


def replay():
    assert all(valid_signature(s) and k > 0 for s,k in SIGNATURES)
    assert not valid_signature([(0,3,False),(1,4,False)])
    counts={w:signature_sum(w,1) for w in universe}
    assert all(counts[w] == signature_sum(w,2) == signature_sum(w,3) for w in universe)
    assert all(all(w.count(c) % 2 == 0 for c in (1,2,3))
               for w in universe if counts[w])
    extra={w for a,b in it.permutations((1,2,3),2)
           for w in [(a,b,b,b,a,b),(a,b,a,b,a,a)]}
    ready=rim|extra
    assert len(ready)==87
    assert all(counts[w]==0 for w in ready)
    example=(1,1,1,2,1,2)
    assert example in old and counts[example] == 1
    checked=0
    for kind,edges,center,support in fillings:
        if kind.startswith(('tree4','one_cycle6_')):
            assert direct(edges,center) == support
            checked+=1
    assert checked==98
    rows=[]
    summary={}
    for kind,edges,center,support in fillings:
        assert support
        bad=support-rim
        unready=support-ready
        mass=sum(counts[w] for w in support)
        assert bad and unready and mass>0
        row={'kind':kind,'edges':edges,'center':center,'support':len(support),
             'bad_words':len(bad),'not_ready_words':len(unready),
             'smallest_bad_word':list(min(bad)),
             'smallest_not_ready_word':list(min(unready)),'model_mass':mass}
        rows.append(row)
        s=summary.setdefault(kind,{'fillings':0,'minimum_bad_words':729,
            'minimum_not_ready_words':729,'minimum_model_mass':mass})
        s['fillings']+=1
        s['minimum_bad_words']=min(s['minimum_bad_words'],len(bad))
        s['minimum_not_ready_words']=min(s['minimum_not_ready_words'],len(unready))
        s['minimum_model_mass']=min(s['minimum_model_mass'],mass)
    assert len(rows)==124
    details=json.dumps(rows,sort_keys=True,separators=(',',':')).encode()
    return {
      'schema':1,
      'evidence':'FINITE_PROGRAM_OBSTRUCTION_TO_THE_STATED_INFORMATION_TESTS',
      'scope':'All simple six-boundary triangulated discs with zero or one interior vertex (98), plus26 explicitly enumerated disconnected or wire fillings. Not all conceivable replacements.',
      'source':'https://arxiv.org/pdf/1907.04066v2',
      'attribution':'Signed noncrossing count identities: Dvorak and Lidicky, Section2. Literal L0 relations follow the HFM/BGM construction and are computed by check_fullerene_l0_contract.py.',
      'joint_boundary_words_checked':len(universe),
      'parity_words':sum(all(w.count(c)%2==0 for c in (1,2,3)) for w in universe),
      'rim_words':len(rim),'checked_finishing_words':len(ready),
      'independent_direct_star_checks':checked,'total_fillings':len(rows),
      'direct_or_checked_finishing_inclusions':0,
      'model':{'signed_terms':len(SIGNATURES),'positive_words':sum(v>0 for v in counts.values()),
          'maximum_word_weight':max(counts.values()),'all_three_pair_identities':True,
          'positive_only_on_parity_words':True,'rim_mass':sum(counts[w] for w in rim),
          'finishing_mass':sum(counts[w] for w in ready),
          'smaller_path_mass':sum(counts[w] for w in old),
          'example_path_word':list(example),
          'minimum_filling_mass':min(r['model_mass'] for r in rows)},
      'summary':summary,'witness_rows_sha256':hashlib.sha256(details).hexdigest(),
      'source_sha256':{Path(__file__).name:hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
          'check_fullerene_l0_contract.py':hashlib.sha256(Path(__file__).with_name('check_fullerene_l0_contract.py').read_bytes()).hexdigest()},
      'limitations':['No physical realization of the abstract model is asserted.',
          'No impossibility of a geometry-sensitive or joint-component proof follows.',
          'No P2 repair, catalogue reduction or runtime saving is established.']},rows


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check',action='store_true')
    parser.add_argument('--details',action='store_true')
    args=parser.parse_args()
    result,rows=replay()
    if args.check:
        assert result == json.loads(Path(__file__).with_name('p2-small-fillings-measurements.json').read_text())
        print('Small fillings, exact Tait supports and integral count-model replay passed.')
    elif args.details:
        print(json.dumps(rows,indent=2))
    else:
        print(json.dumps(result,indent=2))


if __name__ == '__main__':main()
