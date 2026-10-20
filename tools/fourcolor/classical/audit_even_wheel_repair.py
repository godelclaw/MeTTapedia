"""Franklin's even-wheel contraction, with exact joint reconstruction.

The target has an even hub, hexagonal neighbours and disjoint adjacent
pentagon pairs. Retained shared hats are independent; arbitrary exterior
edges are permitted except between those contracted hats. Contract the
connected hub/petal/hat cluster. Every smaller colouring gives two-colour
lists around an even cycle. The standard cycle-list argument reconstructs
all petals, retaining the ENTIRE exterior witness.
"""
from pathlib import Path
from itertools import product
from collections import Counter
from hashlib import sha256
import argparse
import re
import sys,json,time
from audit_capped_triangle_strip import from_faces,map_iso
from configuration_map_isomorphism import records, EXPECTED_HASHES
import networkx as nx
ROOT=Path(__file__).resolve().parents[3]
LEAN=ROOT/'lean/fourcolor-classical/MettapediaFourColor'

if not __debug__:
    raise SystemExit('Run without Python optimization: assertions are audit checks.')

def geometry(n,pairs):
    assert n>=4 and n%2==0
    ends=[j for i in pairs for j in (i,(i+1)%n)]
    assert len(set(ends))==len(ends)
    h=0;p=list(range(1,n+1));H={i:n+1+i for i in range(n)};T={i:2*n+1+i for i in range(n)}
    for i in pairs:H.pop(i);T[(i+1)%n]=T[i]
    faces=[];boundary=[]
    for i in range(n):
        prev=(i-1)%n;faces.append([h,p[i],p[(i+1)%n]])
        if i in H:faces.append([p[i],H[i],p[(i+1)%n]])
        else:faces.append([p[i],T[i],p[(i+1)%n]])
        chain=([H[prev]] if prev in H else [])+[T[i]]+([H[i]] if i in H else [])
        faces.extend([p[i],a,b] for a,b in zip(chain,chain[1:]))
        if prev in H:boundary.append(H[prev])
        if prev in H or T[i]!=T[prev]:boundary.append(T[i])
    assert len(boundary)==len(set(boundary))==2*(n-len(pairs))
    # Boundary and facial orientations agree with from_faces' verifier.
    faces.append(boundary[::-1])
    names={v:i for i,v in enumerate(boundary+sorted(set(v for face in faces for v in face)-set(boundary)))}
    faces=[[names[v] for v in face] for face in faces];boundary=[names[v] for v in boundary]
    h=names[h];p=[names[v] for v in p];H={i:names[v] for i,v in H.items()};T={i:names[v] for i,v in T.items()}
    g=from_faces(faces,boundary)
    assert [len(g['adjacency'][v]) for v in p]==[5 if i in ends else 6 for i in range(n)]
    K={h,*p,*H.values()}
    assert all(not(g['adjacency'][a]&set(H.values())) for a in H.values())
    return g,K,p,H,T

def cycle_lists(A,b):
    """One variable-length argument; no precomputed colouring table."""
    n=len(b);assert n%2==0 and all(x!=A for x in b)
    if len(set(b))==1:
        c=[x for x in range(4) if x not in (A,b[0])]
        out=[c[i%2] for i in range(n)];kind='constant-alternation'
    else:
        k=next(i for i in range(n) if b[i]!=b[(i-1)%n]);order=[(k+i)%n for i in range(n)]
        out=[None]*n;out[k]=b[(k-1)%n]
        for previous,i in zip(order,order[1:]):
            out[i]=next(x for x in range(4) if x not in (A,b[i],out[previous]))
        kind='first-change-greedy'
    assert all(out[i] not in (A,b[i]) and out[i]!=out[(i+1)%n] for i in range(n))
    return out,kind

def consumer(n,pairs,source_record=None):
    g,K,p,H,T=geometry(n,pairs);adj=g['adjacency'];boundary=g['ring']
    if source_record:
        match=map_iso(g,source_record);assert match is not None
    else:match=None
    # Close the disk by an exterior apex; retain all boundary vertices.
    apex=max(adj)+1;G={v:set(ns) for v,ns in adj.items()};G[apex]=set(boundary)
    for v in boundary:G[v].add(apex)
    image={v:-1 if v in K else v for v in G};S={v:set() for v in set(image.values())}
    for u in G:
        for v in G[u]:
            if image[u]!=image[v]:S[image[u]].add(image[v])
    assert len(S)<len(G)
    assert nx.is_connected(nx.Graph([(u,v) for u in K for v in G[u] if v in K]))
    for X in (G,S):
        graph=nx.Graph();graph.add_nodes_from(X);graph.add_edges_from((u,v) for u in X for v in X[u]);assert nx.check_planarity(graph)[0]
    free=sorted(set(T.values()));hist=Counter();tested=0
    for values in product((2,3),repeat=len(free)):
        C={-1:0,apex:1}|dict(zip(free,values));assert set(C)==set(S)
        assert all(C[u]!=C[v] for u in S for v in S[u])
        col={v:C[image[v]] for v in G};petals,kind=cycle_lists(C[-1],[C[T[i]] for i in range(n)]);hist[kind]+=1
        col.update(zip(p,petals))
        assert all(col[u]!=col[v] for u in G for v in G[u])
        assert all(col[v]==C[image[v]] for v in G if v not in p)
        tested+=1
    return dict(hub_degree=n,pentagon_pairs=pairs,target_vertices=len(G),source_vertices=len(S),strict_decrease=len(G)-len(S),smaller_fields_up_to_palette=tested,branches=hist,ring=boundary,cluster=sorted(K),source_bridge=match)


def catalogue_profiles(rs):
    """Discovery only: prescribed interior stars matching the proved domain."""
    def tile(remaining,n):
        if not remaining:return []
        i=min(remaining)
        for start in (i,(i-1)%n):
            block={start,(start+1)%n}
            if block<=remaining:
                tail=tile(remaining-block,n)
                if tail is not None:return [start]+tail
        return None
    hits=[]
    for ordinal,record in enumerate(rs,1):
        adj={v:[] for v in range(1,record['vertices']+1)}
        for v,w in record['darts']:adj[v].append(w)
        core=set(adj)-set(range(1,record['ring']+1))
        for hub in sorted(core):
            petals=adj[hub];n=len(petals)
            if n<6 or n%2 or not set(petals)<=core:continue
            word=[len(adj[v]) for v in petals]
            if any(k not in (5,6) for k in word):continue
            marks=tile({i for i,k in enumerate(word) if k==5},n)
            if marks is None:continue
            assert all(petals[(i+1)%n] in adj[v] for i,v in enumerate(petals))
            assert len({j for i in marks for j in (i,(i+1)%n)})==2*len(marks)
            hits.append(dict(ordinal=ordinal,name=record['name'],hub=hub,
                hub_degree=n,petal_degrees=word,pair_starts=marks,
                whole_core=core=={hub,*petals}))
    return dict(entries_scanned=len(rs),matches=hits,
        scope='Prescribed-star recognition data only; neither catalogue elimination nor general coverage.')


def replay(configurations):
    data=configurations.read_bytes()
    assert sha256(data).hexdigest()==EXPECTED_HASHES['configurations']
    rs=records(data.decode())
    reports=[consumer(6,[0],rs[18]),consumer(8,[],None)]
    # Bind the constructive plane-map data to the two Lean attachment lists.
    code=(LEAN/'EvenWheelConsumers.lean').read_text()
    for tag,n,pairs in [('Six',6,[0]),('Eight',8,[])]:
        block=code.split('namespace '+tag+'\n',1)[1].split('end '+tag,1)[0]
        g,K,petals,hats,free=geometry(n,pairs)
        raw=re.search(r'def neighbors.*?:=\s*!\[(.*?)\]\s*def attach',block,re.S)[1]
        lists=[list(map(int,re.findall(r'some\s+(\d+)',row))) for row in re.findall(r'\[([^]]*)\]',raw)]
        assert all(len(row)==len(set(row)) for row in lists)
        assert [set(row) for row in lists]==[g['adjacency'][v]&set(g['ring']) for v in petals]
        raw=re.search(r'def free.*?:=\s*!\[(.*?)\]',block,re.S)[1]
        assert list(map(int,re.findall(r'some\s+(\d+)',raw)))==[free[i] for i in range(n)]
        assert set(hats.values())=={v for v in g['ring'] if v%2==0}
    controls=[]
    for n in (4,6,8):
        count=Counter()
        for b in product((1,2,3),repeat=n):count[cycle_lists(0,b)[1]]+=1
        controls.append(dict(length=n,branches=count))
    return dict(consumers=reports,controls=controls,catalogue_profiles=catalogue_profiles(rs),
        lean_sources_sha256={name:sha256((LEAN/name).read_bytes()).hexdigest() for name in
            ['EvenWheelListRepair.lean','EvenWheelJointRepair.lean','EvenWheelConsumers.lean',
             'InducedFiveCycleFilling.lean','EvenWheelIndependentHats.lean',
             'EvenWheelAttachmentReading.lean','EvenWheelAmbientModel.lean',
             'EvenWheelNativeRepair.lean','EvenWheelNativeConsumers.lean',
             'EvenWheelDartCarrier.lean','EvenWheelHatPaths.lean',
             'EvenWheelExteriorConnected.lean','QuotientExteriorOrbits.lean',
             'TriangleRestrictionFaceCount.lean','EvenWheelCarrierConnected.lean',
             'EulerFaithfulQuotient.lean','EvenWheelFaceRank.lean',
             'QuotientRegionCounts.lean','EvenWheelCarrierPlanar.lean',
             'QuotientDartColoring.lean','EvenWheelCarrierRepair.lean',
             'EvenWheelCarrierConsumers.lean','ReferenceEvenWheelExclusion.lean',
             'ReferenceWheelReading.lean','R019WheelQuiz.lean',
             'R019WheelRecognition.lean','R019WheelRecognitionAudit.lean',
             'WheelCatalogueResidual.lean','WheelCatalogueSound.lean',
             'WheelComplete.lean','WheelCompleteAudit.lean']},
        catalogue_sha256=sha256(data).hexdigest(),
        provenance='Philip Franklin, The Four Color Problem, American Journal of Mathematics 44 (1922), 225–236, pp.231–232; Robertson–Sanders–Seymour–Thomas; Gonthier/Werner; Chris Emery.',
        primary_source='https://doi.org/10.2307/2370527',
        scope='Program-checked example reconstruction and exact R019 plane-map bridge. Native Lean geometry supplies the matched profile guards, a faithful planar carrier, strict dart descent and complete joint colouring reconstruction. Kernel-checked quiz recognition and complete-assembly dependency removal are recorded separately; this program alone earns no removal credit.',
        lean_assembly_measurement='matched-wheel-assembly-measurements.json',
        independent_dependencies_removed=0)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--configurations',required=True,type=Path)
    group=parser.add_mutually_exclusive_group(required=True)
    group.add_argument('--output',type=Path)
    group.add_argument('--check',type=Path)
    args=parser.parse_args()
    started=time.monotonic();report=replay(args.configurations)
    if args.check:
        assert json.loads(args.check.read_text())==report
    else:
        args.output.write_text(json.dumps(report,indent=2)+'\n')
    print(f"PASS: one uniform even-cycle argument; every source colouring reconstructs; "
          f"R019 18→7 and eight-hexagon wheel 26→10; {time.monotonic()-started:.3f}s; "
          "program checks alone earn no dependency-removal credit.")


if __name__=='__main__':main()
