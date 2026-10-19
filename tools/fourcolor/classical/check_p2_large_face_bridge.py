"""Read back the P2 large-face alternative and an existing fan obstruction.

The first larger member has core degrees(7,5,5,5); saved signed matching
witnesses certify its abstract obstruction. A prescribed-degree(8,5,5,5)
member occurs in the preserved internal-six/no-62 source, with its full
cyclic stars and ordered native ports. Neither the abstract obstruction
nor this colourable source is a physical minimal counterexample.
The replay validates saved witnesses; it does not repeat closure search.
"""
from pathlib import Path
from collections import Counter
import argparse
import hashlib
import json

import networkx as nx

from probe_diamond_contract_family import geometry
from probe_diamond_joint_repair import GEOMETRY, GEOMETRY_SHA256
from probe_diamond_kempe import PERMS, apply_perm, matches, matchg, grammar
from check_p2_structural_inputs import occurrence, patterns, face_walks
from check_p2_internal_six import admission_checks, dual_rotation, embedded_faces
from check_branched_constructor_repair import class_check

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
INPUT=HERE/'p2-hexagon-free-junction-input.json'
SAVED=HERE/'diamond-contract-family-probe.json'
RECEIPT=HERE/'p2-large-face-bridge-measurements.json'


def model(source, n):
    graph,boundary,faces=geometry(source,n-5,0)
    inner=set(graph)-set(boundary)
    assert inner=={6,7,8,9}
    assert {v:len(graph[v]) for v in inner}=={6:n,7:5,8:5,9:5}
    assert len(boundary)==n+1 and len(graph)==n+5
    turns={v:{} for v in graph}
    for f in faces:
        for i,v in enumerate(f):
            a,b=f[i-1],f[(i+1)%len(f)]
            assert a not in turns[v]
            turns[v][a]=b
    rotation={}
    for v,ns in graph.items():
        order=[min(ns)]
        while len(order)<len(ns):order.append(turns[v][order[-1]])
        assert turns[v][order[-1]]==order[0] and set(order)==set(ns)
        rotation[v]=order
    assert Counter(map(len,face_walks(rotation)))==Counter(map(len,faces))
    return dict(rotation=rotation,inner=inner,triangles=[frozenset(f) for f in faces if len(f)==3]),boundary,faces

def replay():
    source=(ROOT/GEOMETRY).read_text()
    assert hashlib.sha256(source.encode()).hexdigest()==GEOMETRY_SHA256
    p7,b7,f7=model(source,7);p8,b8,f8=model(source,8)
    raw=json.loads(INPUT.read_text())
    tri=nx.Graph(raw['triangulation_edges']);admission=admission_checks(tri)
    assert admission['admitted'] and Counter(dict(tri.degree()).values())=={5:52,8:20}
    planar,embedding=nx.check_planarity(tri);assert planar
    ambient={v:list(embedding.neighbors_cw_order(v)) for v in tri}
    assert all(any(len(p['rotation'][v])==6 for v in p['inner']) for p in patterns().values())
    assert occurrence(p7,ambient) is None  # Same internal shape, wrong prescribed degree.
    found=occurrence(p8,ambient)
    assert found is not None
    mapping={int(v):w for v,w in found['vertices'].items()}
    ring=[mapping[v] for v in b8]
    assert len(ring)==len(set(ring))==9
    assert all(tri.has_edge(a,b) for a,b in zip(ring,ring[1:]+ring[:1]))
    central=mapping[8];high=mapping[6];tips=[mapping[7],mapping[9]]
    assert tri.degree(central)==5 and tri.degree(high)==8 and all(tri.degree(v)==5 for v in tips)
    assert set(tri[central])&set(tri[high])==set(tips)
    assert all(frozenset((central,high,v)) in {frozenset(f) for f in face_walks(ambient)} for v in tips)
    lengths=[tri.degree(v) for v in ambient[central]]
    receipt=json.loads(SAVED.read_text())
    for name, expected in receipt['source_sha256'].items():
        assert hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==expected
    assert receipt['insertions']==[2,0]
    assert receipt['boundary']==b7 and receipt['faces']==f7
    assert receipt['counts']['closed_traces']==882
    # This audit uses saved witnesses; it never invokes the closure fixed point.
    words=[tuple(map(int,w)) for w in receipt['closed_words'].split()]
    grams=receipt['closed_chromograms'].split();bad=set(words)
    assert len(words)==len(bad)==len(grams)==882
    assert set(grams)<=set(grammar(8))
    for w,g in zip(words,grams):
        assert matchg(w,g) and matches(g)<=bad
        assert all(apply_perm(w,p) in bad for p in PERMS)
    # Check disjointness by reconstructing the actual vertex-four boundary
    # values and only the four internal vertices, not by regenerating a table.
    def extends(w):
        values=[0]
        for c in w:values.append(values[-1]^c)
        assert values[-1]==0
        fixed=dict(zip(b7,values[:-1]));graph=p7['rotation'];inner=sorted(p7['inner'])
        def solve(i):
            if i==len(inner):return True
            v=inner[i];used={fixed[z] for z in graph[v] if z in fixed}
            for c in set(range(4))-used:
                fixed[v]=c
                if solve(i+1):return True
            fixed.pop(v,None)
            return False
        return solve(0)
    assert all(not extends(w) for w in words)
    ordinary=dict(enumerate(map(int,'001012132323')))
    assert all(ordinary[a]!=ordinary[b] for a,ns in p7['rotation'].items() for b in ns)
    ordinary_word=tuple(ordinary[a]^ordinary[b] for a,b in zip(b7,b7[1:]+b7[:1]))
    assert ordinary_word not in bad and extends(ordinary_word)
    base,_,_=geometry(source,0,0)
    assert 1 in base[0] and 1 not in p7['rotation'][0]
    assert ordinary[0]==ordinary[1]
    # Translate this very ordered ring to the original cubic patch.
    rotation,face_to_vertex=dual_rotation(tri)
    _,cubic_faces,cubic_labels=class_check(rotation)
    potential=raw['vertex_colours']
    assert len(potential)==len(tri) and all(0<=c<4 for c in potential)
    assert all(potential[a]!=potential[b] for a,b in tri.edges())
    field={tuple(sorted((a,b))):potential[face_to_vertex[cubic_labels[a,b]]] ^
           potential[face_to_vertex[cubic_labels[b,a]]]
           for a,ns in rotation.items() for b in ns}
    assert all({field[tuple(sorted((a,b)))] for b in ns}=={1,2,3}
               for a,ns in rotation.items())
    selected_dual={mapping[v] for v in p8['inner']}
    selected_faces={f for f,v in face_to_vertex.items() if v in selected_dual}
    inside={a for f in selected_faces for a,b in cubic_faces[f]}
    assert len(selected_faces)==4 and len(inside)==15
    internal={tuple(sorted((a,b))) for a in inside for b in rotation[a] if b in inside}
    cut={(a,b) for a in inside for b in rotation[a] if b not in inside}
    assert len(internal)==18 and len(cut)==9
    _,triangles=embedded_faces(tri);triangles.sort(key=lambda f:tuple(sorted(f)))
    ordered_ports=[]
    for a,b in zip(ring,ring[1:]+ring[:1]):
        two=[i for i,f in enumerate(triangles) if {a,b}<=set(f)]
        assert len(two)==2
        x,=[i for i in two if i in inside];y,=[i for i in two if i not in inside]
        ordered_ports.append((x,y))
    assert set(ordered_ports)==cut
    rho={(a,b):(a,ns[(i+1)%3]) for a,ns in rotation.items() for i,b in enumerate(ns)}
    returns=[]
    for d in ordered_ports:
        step=rho[d];seen=set()
        while step not in cut:
            assert step not in seen and step[1] in inside
            seen.add(step);step=rho[step[::-1]]
        returns.append(ordered_ports.index(step))
    assert any(returns==[(i+sign)%9 for i in range(9)] for sign in (1,-1))
    # The previous off-ring contraction certificate gives a literal witness,
    # not an inference from the number of blocked colourings.
    selected={(0,6),(1,6)}
    edges=list(map(tuple,receipt['edges']))
    indices={edges.index(e) for e in selected}
    encoded,=[row.split(':')[1] for row in receipt['contract_witnesses'].split()
              if {ord(c)-65 for c in row.split(':')[0]}==indices]
    colours=dict(enumerate(map(int,encoded)))
    assert all((colours[a]==colours[b])==(tuple(sorted((a,b))) in selected)
               for a,ns in p7['rotation'].items() for b in ns)
    contract_word=tuple(colours[a]^colours[b] for a,b in zip(b7,b7[1:]+b7[:1]))
    assert contract_word in bad

    example=(1,1,1,2,3,1,2,3)
    assert example in bad
    result=dict(geometric_family='Four internal vertices inducing a diamond; prescribed degrees(n,5,5,5), boundary n+1',
     first_large_member=dict(n=7,boundary=b7,internal_degrees={v:len(p7['rotation'][v]) for v in p7['inner']},
     verified_saved_abstract_closed_words=882,saved_inserted_side_contract_blocked=144,
     example_word=example,positive_extension_control=ordinary_word,
     subdivision_erases_old_boundary_edge=True,
     proper_fan_colour_witness_does_not_restrict_to_base=True,
     verified_actual_side_contract_word=contract_word,new_closure_search=False,
     physical_exterior_for_bad_set_claimed=False,
     general_Lean_ValidContract_bridge_claimed=False),
     actual_structural_control=dict(triangulation_vertices=72,cubic_vertices=140,
     internal_six=True,retained62_absence=True,core_vertices=dict(high=high,central=central,tips=tips),
     central_neighbour_lengths=lengths,central_pentagonal_incidences=lengths.count(5),
     complete_core_degrees_and_cyclic_orders=True,wrong_prescribed_degree_rejected=True,all_inner_triangles_facial=True,
     ordered_boundary=ring,injective_boundary=True,
     native_cubic_core_vertices=sorted(inside),native_internal_edges=18,
     native_ordered_ports=ordered_ports,exact_native_port_return=returns,
     complete_original_colouring_witness_checked=True,
     MCE_claimed=False,global_minimum_claimed=False,trapped_class_claimed=False),
     no_new_ambient_graphs=True,no_colour_or_Kempe_class_census=True,new_closure_search=False,
        saved_four_internal_variable_verification=True,new_Lean=False,
     scope='The structural large-face alternative is a genuine already-tested fan family. Its n7 abstract obstruction rejects the old unconditional fan repair, not MCE-dependent physical relocation.')

    files=[Path(__file__),INPUT,SAVED,ROOT/GEOMETRY,
        HERE/'probe_diamond_contract_family.py',HERE/'probe_diamond_joint_repair.py',
        HERE/'probe_diamond_kempe.py',HERE/'diamond_coloring_alternatives.py',
        HERE/'check_p2_structural_inputs.py',HERE/'check_p2_internal_six.py',
        HERE/'check_branched_constructor_repair.py']
    result['source_sha256']={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in files}
    return result


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check',action='store_true')
    args=parser.parse_args()
    result=json.loads(json.dumps(replay()))
    if args.check:
        assert result==json.loads(RECEIPT.read_text())
    else:
        RECEIPT.write_text(json.dumps(result,indent=2)+'\n')
    print('P2 large-face bridge: exact native degree-eight fan and saved degree-seven obstruction PASS; MCE-dependent relocation remains open.')


if __name__=='__main__':
    main()
