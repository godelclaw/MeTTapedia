#!/usr/bin/env python3
"""Replay two incompatible fixed cap choices and one adaptive parity choice.

The literal rotations retain parallel edges, their facial triangles and
cyclic vertex fibres. The 27-vertex example refutes universal raw-cap
odd-budget preservation even beyond the off-core degree-sum guard.
Its companion 25-vertex example refutes always deleting the cap hub.
Neither fixture asserts original-wheel reachability.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import check_native_triangle_odd_budget as original

def alpha(d):
    return d[0], not d[1]


def restrict(permutation, kept):
    out = {}
    for d in kept:
        e = permutation[d]
        n = 1
        while e not in kept:
            e = permutation[e]
            n += 1
            assert n <= len(permutation)
        out[d] = e
    assert set(out.values()) == kept
    return out


def cycles(permutation):
    unseen = set(permutation)
    result = []
    while unseen:
        d = min(unseen, key=repr)
        f, e = [], d
        while not f or e != d:
            assert e in unseen
            unseen.remove(e)
            f.append(e)
            e = permutation[e]
        result.append(f)
    return result


def stats(rho, face, label):
    darts = set(rho)
    assert darts == set(face) == set(rho.values()) == set(face.values())
    assert all(alpha(d) in darts and label(d) != label(alpha(d)) for d in darts)
    assert all(rho[alpha(d)] == face[d] and label(rho[d]) == label(d) for d in darts)
    vertices = {label(d) for d in darts}
    nodes = cycles(rho)
    assert len(nodes) == len(vertices)
    assert all(len({label(d) for d in f}) == 1 for f in nodes)
    faces = cycles(face)
    assert set(map(len, faces)) <= {2, 3}
    assert len(vertices) - len(darts) // 2 + len(faces) == 2
    adjacent = {frozenset((label(d), label(alpha(d)))) for d in darts}
    degree = Counter(label(d) for d in darts)
    return faces, adjacent, degree, dict(vertices=len(vertices), darts=len(darts),
        faces=len(faces), face_sizes=dict(Counter(map(len, faces))))


def dart(a, b):
    assert a != b
    return tuple(sorted((a, b))), a > b


def from_faces(faces):
    face = {}
    label = {}
    for a, b, c in faces:
        walk = [dart(a, b), dart(b, c), dart(c, a)]
        for d, e in zip(walk, walk[1:] + walk[:1]):
            assert d not in face
            face[d] = e
            label[d] = d[0][int(d[1])]
    assert all(alpha(d) in face for d in face)
    rho = {d: face[alpha(d)] for d in face}
    stats(rho, face, label.__getitem__)
    return rho, face, label


def summary(rho, face, label, core):
    faces, edges, degree, shape = stats(rho, face, label.__getitem__)
    assert all(len(f) == 3 for f in faces)
    graph = {v: set() for v in degree}
    for edge in edges:
        a, b = tuple(edge)
        graph[a].add(b)
        graph[b].add(a)
    seen, todo = {core}, [core]
    while todo:
        for w in graph[todo.pop()] - seen:
            seen.add(w)
            todo.append(w)
    assert seen == set(graph)
    assert all(degree[v] <= 6 for v in degree if v != core)
    assert all(degree[v] >= 5 for v in degree if v != core and core not in graph[v])
    remote_fives = sum(degree[v] == 5 for v in degree if v != core and core not in graph[v])
    assert remote_fives <= 12
    return degree, graph, dict(**shape, core_degree=degree[core],
        odd_noncore=sum(degree[v] % 2 for v in degree if v != core),
        remote_fives=remote_fives,
        low_fringe=sorted(v for v in graph[core] if degree[v] <= 4))


def delete_three(rho, face, label, point):
    spokes = [point, rho[point], rho[rho[point]]]
    assert rho[spokes[-1]] == point
    neighbours = [label[alpha(d)] for d in spokes]
    assert len(set(neighbours)) == 3
    removed = {*spokes, *(alpha(d) for d in spokes)}
    assert len(removed) == 6
    kept = set(rho) - removed
    new_rho = restrict(rho, kept)
    new_face = {d: new_rho[alpha(d)] for d in kept}
    new_label = {d: label[d] for d in kept}
    return new_rho, new_face, new_label, neighbours


def inverse_two(state,point,new_vertex):
    r,f,l=state
    x,y=l[point],l[alpha(point)]
    assert new_vertex not in l.values()
    other=('parallel',False)
    cx=('new_core_edge',False)
    cy=('new_other_edge',False)
    e=alpha(point)
    previous={v:k for k,v in f.items()}[e]
    out=dict(f)
    out[previous]=alpha(other)
    out[alpha(other)]=f[e]
    # The two new facial triangles are y-x-new and x-y-new.
    out[e]=cx
    out[cx]=alpha(cy)
    out[alpha(cy)]=e
    out[other]=cy
    out[cy]=alpha(cx)
    out[alpha(cx)]=other
    lab=dict(l)
    lab.update({other:x,alpha(other):y,cx:x,alpha(cx):new_vertex,
                cy:y,alpha(cy):new_vertex})
    return ({d:out[alpha(d)] for d in out},out,lab)


def tag(state,name):
    r,f,l=state
    convert=lambda d:((name,d[0]),d[1])
    return ({convert(d):convert(e) for d,e in r.items()},
            {convert(d):convert(e) for d,e in f.items()},
            {convert(d):v for d,v in l.items()})


def edge_join(left,right,c,a):
    r1,f1,l1=tag(left,'left')
    r2,f2,l2=tag(right,'right')
    e1=next(d for d in r1 if l1[d]==c and l1[alpha(d)]==a)
    e2=next(d for d in r2 if l2[d]==c and l2[alpha(d)]==a)
    p1={v:k for k,v in r1.items()}[alpha(e1)]
    p2={v:k for k,v in r2.items()}[alpha(e2)]
    r={**r1,**r2}
    r[e1],r[e2]=r[e2],r[e1]
    r[p1],r[p2]=r[p2],r[p1]
    f={d:r[alpha(d)] for d in r}
    return r,f,{**l1,**l2}


def triangle_join(left,right,vertices):
    _,fa,la=tag(left,'triangle_left')
    _,fb,lb=tag(right,'triangle_right')
    ca=next(w for w in cycles(fa) if {la[d] for d in w}==set(vertices))
    cb=next(w for w in cycles(fb) if {lb[d] for d in w}==set(vertices))
    boundary_a={(la[d],la[alpha(d)]):d for d in ca}
    if not all((lb[d],lb[alpha(d)]) in {(b,a) for a,b in boundary_a} for d in cb):
        # Reverse the whole second oriented sphere, preserving edge identities.
        fb={alpha(v):alpha(k) for k,v in fb.items()}
        cb=next(w for w in cycles(fb) if {lb[d] for d in w}==set(vertices))
    rename={}
    for d in cb:
        a,b=lb[d],lb[alpha(d)]
        rename[alpha(d)]=boundary_a[b,a]
    out={}
    lab={}
    for f,l,cap in [(fa,la,set(ca)),(fb,lb,set(cb))]:
        for d,e in f.items():
            if d in cap:continue
            nd,ne=rename.get(d,d),rename.get(e,e)
            assert nd not in out
            out[nd]=ne
            lab[nd]=l[d]
    assert all(alpha(d) in out for d in out)
    return {d:out[alpha(d)] for d in out},out,lab


def build():
    m=original
    faces=m.cap()
    for i,t in enumerate(m.INSERTIONS):faces=m.insert(faces,t,10+i)
    t=next(t for t in faces if set(t)=={0,2,8})
    large=from_faces(m.insert(faces,t,500))
    tetra=from_faces([(0,8,9),(0,9,200),(0,200,8),(8,200,9)])
    base=[]
    for i in range(6):
        a,b=201+i,201+(i+1)%6
        base.extend([(0,a,b),(207,b,a)])
    state=from_faces(base)
    point=next(d for d in state[0] if state[2][d]==0 and state[2][alpha(d)]==201)
    inserted=inverse_two(state,point,200)
    small=edge_join(tetra,inserted,0,200)
    whole=triangle_join(large,small,{0,8,9})
    return large,small,whole


def adaptive_case(name,left,right,whole):
    rho,face,label=whole
    degree,graph,source=summary(rho,face,label,0)
    assert min(degree.values())>=3 and source['odd_noncore']==12
    point=next(d for d in rho if label[d]==9 and label[alpha(d)]==0)
    spokes=[point]
    for _ in range(3):spokes.append(rho[spokes[-1]])
    rim=[label[alpha(d)] for d in spokes]
    assert rim[2]==8 and 8 in graph[0]
    cut={spokes[0][0],spokes[2][0]}
    chords={d[0] for d in rho if label[d]==0 and label[alpha(d)]==8}
    assert len(chords)==1
    cut|=chords
    facial=cycles(face)
    owner={d:i for i,f in enumerate(facial) for d in f}
    adjacent={i:set() for i in range(len(facial))}
    for d in rho:
        if d[0] not in cut:adjacent[owner[d]].add(owner[alpha(d)])
    parts=[]
    unseen=set(adjacent)
    while unseen:
        seen={min(unseen)}
        todo=list(seen)
        while todo:
            for x in adjacent[todo.pop()]-seen:seen.add(x);todo.append(x)
        unseen-=seen
        parts.append(seen)
    assert len(parts)==2
    children=[]
    for part in parts:
        keep={d for d in rho if owner[d] in part or owner[alpha(d)] in part}
        r=restrict(rho,keep)
        f={d:r[alpha(d)] for d in keep}
        lab={d:label[d] for d in keep}
        deg,_,raw=summary(r,f,lab,0)
        assert deg[9]==3
        p=next(d for d in r if lab[d]==9 and lab[alpha(d)]==0)
        deleted=delete_three(r,f,lab,p)[:3]
        after=summary(*deleted,0)[2]
        interior=sum(n%2 for v,n in deg.items() if v not in {0,8,9})
        assert interior>=1
        chosen=after if deg[8]%2 else raw
        assert chosen['odd_noncore']<=interior+1<=source['odd_noncore']
        children.append(dict(raw=raw,opposite_degree=deg[8],interior_odd=interior,
                             after_hub_deletion=after,
                             choice='delete' if deg[8]%2 else 'retain',
                             selected_odd=chosen['odd_noncore']))
    expected=sorted(summary(*s,0)[2]['odd_noncore'] for s in (left,right))
    assert sorted(x['raw']['odd_noncore'] for x in children)==expected
    assert sum(x['interior_odd'] for x in children)<=source['odd_noncore']
    return dict(name=name,source=source,rim_degrees=[degree[v] for v in rim],children=children)


def replay():
    left,right,whole=build()
    over=adaptive_case('over_guard_27',left,right,whole)
    left_faces,right_faces=original.cap(),original.cap()
    for i,t in enumerate(original.INSERTIONS):
        left_faces=original.insert(left_faces,t,10+i)
    seam={0,8,9}
    right_faces=[tuple(v if v in seam else v+100 for v in f) for f in right_faces]
    left,right=from_faces(left_faces),from_faces(right_faces)
    keep=adaptive_case('fixed_deletion_25',left,right,triangle_join(left,right,seam))
    assert sum(over['rim_degrees'][i] for i in (1,3))==11
    assert max(x['raw']['odd_noncore'] for x in over['children'])==13
    assert max(x['after_hub_deletion']['odd_noncore'] for x in keep['children'])==13
    return dict(status='program_checked_fixed_native_controls',cases=[over,keep],
                raw_retention_claim_refuted=True,unconditional_hub_deletion_claim_refuted=True,
                adaptive_parity_choices_pass=True,
                original_source_reachability_proved=False,
                universal_native_triangle_supplier_proved=False,
                reembedding_used=False,colouring_search_used=False,
                scope='Two explicit native spherical constructions. Independent of the Lean proofs. '
                      'No original-source reachability or universal cap construction inferred.')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path)
    args=parser.parse_args()
    result=json.dumps(replay(),indent=2)+'\n'
    if args.output:args.output.write_text(result)
    else:print(result,end='')
