"""Independent replay of one frozen facial input and unrestricted repair.

This reads rotations and edge fields directly and computes current maximal
components by edge adjacency. It neither enumerates colouring classes nor
uses the previous program's component or face routines.
"""
from collections import Counter
from itertools import permutations, product
import argparse
import hashlib
import re
import json
from pathlib import Path
import networkx as nx

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
LEAN = REPO/'lean/mettapedia/Mettapedia/GraphTheory/FourColor'
PROOF = LEAN/'L0FacialHistoryObstruction.lean'


def edge(u,v): return tuple(sorted((u,v)))


def facewalk(rotation):
    seen, faces = set(), []
    for u in sorted(rotation):
        for v in rotation[u]:
            if (u,v) in seen: continue
            d, face = (u,v), []
            while d not in seen:
                seen.add(d); face.append(d)
                a,b=d
                d=b,rotation[b][(rotation[b].index(a)+1)%len(rotation[b])]
            assert d==face[0]
            faces.append(face)
    return faces


def components(state,inc,pair):
    active={e for e,c in enumerate(state) if c in pair}
    result=[]
    while active:
        seed=min(active); found={seed}; queue=[seed]
        for e in queue:
            for f in sorted(active-found):
                if set(inc[e])&set(inc[f]):found.add(f);queue.append(f)
        active-=found
        adjacency={e:sorted(f for f in found if e!=f and set(inc[e])&set(inc[f])) for e in found}
        ends=[e for e in found if len(adjacency[e])==1]
        cursor=min(ends or found); order=[cursor]
        while len(order)<len(found):
            cursor=next(f for f in adjacency[cursor] if f not in order)
            order.append(cursor)
        result.append(order)
    return result


def rim(w):
    for s,z in product((1,2,3),repeat=2):
        x=[s^w[0]]
        for b in (z,w[1],w[2],w[3],z,w[4]):x.append(x[-1]^b)
        x+=[s,z]
        stars=[(x[7],w[0],x[0]),(x[0],x[8],x[1]),(x[1],w[1],x[2]),
               (x[2],w[2],x[3]),(x[3],w[3],x[4]),(x[4],x[8],x[5]),
               (x[5],w[4],x[6]),(x[6],w[5],x[7])]
        if all(set(t)=={1,2,3} for t in stars):return x
    return None


def replay():
    text=PROOF.read_text()
    def vector(name):
        row=re.search(r'^def '+name+r'\b[^\n]*:= !\[([0-9, ]+)\]',text,re.MULTILINE)
        assert row is not None,name
        return tuple(1+int(c) for c in row.group(1).split(','))
    def block(name):
        row=re.search(r'^(?:private )?def '+name+r'\b.*?(?=^(?:private )?(?:def|theorem) |^end )',text,re.MULTILINE|re.DOTALL)
        assert row is not None,name
        return row.group()
    masks=[list(map(int,a.split(','))) for a in re.findall(r'\{([0-9, ]+)\}',block('faceEdges'))]
    histories=[]
    for component,following in [('firstComponent','afterFirstAssignment'),('secondComponent','afterSecondAssignment')]:
        row=re.search(r'swap_apply_of_chain ([0-9]+) ([0-9]+) '+component+r' \[([0-9, ]+)\]',text)
        assert row is not None,component
        histories.append({'pair':[1+int(row.group(1)),1+int(row.group(2))],
                          'actual_component':list(map(int,row.group(3).split(','))),
                          'target_field':vector(following)})
    w={'initial_field':vector('initialAssignment'),'literal_face_edge_masks':masks,
       'unrestricted_history_to_ready':histories}
    encoded_channels=[list(map(int,a.split(','))) for a in re.findall(r'(?<!!)\[([0-9, ]+)\]',block('channelData'))]
    source=HERE/'l0-neutral-minimum-input.json'
    case=json.loads(source.read_text())
    old={int(v):list(ws) for v,ws in case['smaller_rotation'].items()}
    new={int(v):list(ws) for v,ws in case.get('larger_rotation',case.get('source_rotation')).items()}
    for rotation in [old,new]:
        graph=nx.Graph((u,v) for u,vs in rotation.items() for v in vs)
        assert all(len(vs)==3 and len(set(vs))==3 for vs in rotation.values())
        assert all(u in rotation[v] for u,vs in rotation.items() for v in vs)
        assert nx.node_connectivity(graph)==3
        faces=facewalk(rotation)
        assert len(rotation)-graph.number_of_edges()+len(faces)==2
        count=Counter(map(len,faces))
        assert count[5]==12 and set(count)<={5,6}
        assert all(len({u for u,_ in f})==len(f) for f in faces)
    path=case['path']; ports=[tuple(p) for p in case['ports']]
    retained=sorted(set(old)-set(path)); label={v:i for i,v in enumerate(retained)}
    edges=sorted({edge(v,u) for v in retained for u in old[v] if u in label})
    inc=[sorted([label[u],label[v]]) for u,v in edges]+[[label[v]] for _,v in ports]
    incidence_source=LEAN/'L0DefectMonotoneTrap.lean'
    encoded_inc=re.search(r'^def inc[^\n]+',incidence_source.read_text(),re.MULTILINE).group()
    encoded_inc=[list(map(int,a.split(','))) for a in re.findall(r'\{([0-9, ]+)\}',encoded_inc)]
    assert inc==encoded_inc
    stars=[[e for e,vs in enumerate(inc) if v in vs] for v in range(len(retained))]
    assert all(len(star)==3 for star in stars)
    def proper(state):return all({state[e] for e in star}=={1,2,3} for star in stars)
    initial=tuple(w['initial_field']); assert proper(initial)
    field=dict(zip(edges,initial))
    field.update({edge(a,v):initial[len(edges)+p] for p,(a,v) in enumerate(ports)})
    word=initial[-6:]; x0=word[0]^word[5];x1=x0^word[4];x2=x1^word[1]
    assert {x2,word[2],word[3]}=={1,2,3}
    field.update({edge(path[i],path[i+1]):c for i,c in enumerate([x0,x1,x2])})
    assert set(field)=={edge(v,u) for v,ws in old.items() for u in ws}
    assert all({field[edge(v,u)] for u in ws}=={1,2,3} for v,ws in old.items())
    assert rim(word) is None and len(set(word))==3
    opened={label[v]:[label[u] if u in label else len(retained)+next(p for p,leg in enumerate(ports) if leg==(u,v)) for u in old[v]] for v in retained}
    opened.update({len(retained)+p:[label[v]] for p,(_,v) in enumerate(ports)})
    lookup={edge(*vs):e for e,vs in enumerate(inc) if len(vs)==2}
    lookup.update({edge(label[v],len(retained)+p):len(edges)+p for p,(_,v) in enumerate(ports)})
    masks=[set(lookup[edge(u,v)] for u,v in f) for f in facewalk(opened)]
    assert sorted(map(sorted,masks))==sorted(w['literal_face_edge_masks'])
    assert sum(set(range(len(edges),len(edges)+6))<=mask for mask in masks)==1
    current=[]
    for pair in [(1,2),(1,3),(2,3)]:
        for chain in components(initial,inc,pair):
            assert not any(set(chain)<=mask for mask in masks)
            current.append({'pair':pair,'ordered_chain':chain})
    assert sorted(sorted(c['ordered_chain']) for c in current)==sorted(sorted(c) for c in encoded_channels)
    for palette in permutations((1,2,3)):
        changed=tuple(palette[c-1] for c in initial)
        assert proper(changed) and rim(changed[-6:]) is None
        for pair in [(1,2),(1,3),(2,3)]:
            assert all(not any(set(chain)<=mask for mask in masks) for chain in components(changed,inc,pair))
    state=initial; history=[]
    for command in w['unrestricted_history_to_ready']:
        pair=tuple(command['pair']); selected=set(command['actual_component'])
        chain=next(c for c in components(state,inc,pair) if set(c)==selected)
        following=tuple(sum(pair)-c if e in selected else c for e,c in enumerate(state))
        assert following==tuple(command['target_field']) and proper(following)
        history.append({'pair':pair,'ordered_chain':chain,'after':following});state=following
    completion=rim(state[-6:]); assert completion is not None and len(history)==2
    owners=[new[v][old[v].index(a)] for a,v in ports]
    assert all(new[v][i]==u for v in retained for i,u in enumerate(old[v]) if u in label)
    core=set(new)-set(retained); assert len(core)==8
    vertices=[owners[0],None,owners[1],owners[2],owners[3],None,owners[4],owners[5]]
    remaining=core-set(owners); assert len(remaining)==2
    vertices[1]=next(v for v in remaining if vertices[0] in new[v] and vertices[2] in new[v])
    vertices[5]=next(v for v in remaining if v!=vertices[1])
    target=dict(zip(edges,state))
    target.update({edge(owners[p],v):state[len(edges)+p] for p,(_,v) in enumerate(ports)})
    target.update({edge(vertices[i],vertices[(i+1)%8]):completion[i] for i in range(8)})
    target[edge(vertices[1],vertices[5])]=completion[8]
    assert set(target)=={edge(v,u) for v,ws in new.items() for u in ws}
    assert all({target[edge(v,u)] for u in ws}=={1,2,3} for v,ws in new.items())
    sources=[Path(__file__).resolve(),PROOF,LEAN/'L0FacialHistoryObstructionAudit.lean',source,incidence_source]
    return {'endpoint_vertices':[len(old),len(new)],'endpoint_vertex_connectivity':[3,3],
            'endpoint_spherical_rotations_checked':True,'endpoint_faces_only_five_or_six':True,
            'literal_source_incidence_checked':True,'complete_face_masks':len(masks),
            'actual_initial_components':len(current),'nontrivial_facial_components':0,
            'palette_variants_checked':6,'unrestricted_component_switches':len(history),
            'literal_old_and_new_full_colourings_checked':True,'colourings_enumerated':0,
            'global_L0_refuted':False,
            'sha256':{str(p.relative_to(REPO)):hashlib.sha256(p.read_bytes()).hexdigest() for p in sources}}



def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check',action='store_true')
    args=parser.parse_args()
    result=replay()
    if args.check:
        saved=json.loads((HERE/'l0-facial-history-obstruction-measurements.json').read_text())
        assert saved['program_result']==result
        print('Facial obstruction replay passed: complete native rotations and fields, seven actual components, all faces, six palettes and two unrestricted switches.')
    else:
        print(json.dumps(result,indent=2))


if __name__=='__main__':main()
