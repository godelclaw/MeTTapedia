"""Native capped annuli: distinct maps for planarity and colour reconstruction."""
from collections import Counter
from itertools import combinations
import json
import networkx as nx
from check_supplied_fan_geometry import native,capped_antiprism


def cap(vertices,faces):
    count=Counter(frozenset(e) for t in faces for e in combinations(t,2))
    edges=[(t[j],t[(j+1)%3]) for t in faces for j in range(3)
           if count[frozenset((t[j],t[(j+1)%3]))]==1]
    nxt=dict(edges);assert len(nxt)==len(edges)
    ring=[min(nxt)]
    while nxt[ring[-1]]!=ring[0]:
        ring.append(nxt[ring[-1]])
    assert len(ring)==len(edges)
    assert len(vertices)-len(count)+len(faces)==1
    return dict(vertices=vertices,faces=faces,ring=ring)


def wheel(p):
    return cap(list(range(p+1)),[(0,i+1,(i+1)%p+1) for i in range(p)])


def ico():
    vs,fs=capped_antiprism(5)
    pole=vs[0]
    return cap([v for v in vs if v!=pole],[f for f in fs if pole not in f])


def assemble(A,B,H,twist=0):
    p=len(A['ring']);assert len(B['ring'])==p and H>=1
    def lift(C,side,v):
        if v in C['ring']:
            i=C['ring'].index(v)
            return ('row',0 if side==0 else H,i if side==0 else (twist-i)%p)
        return ('cap',side,v)
    faces=[tuple(lift(C,side,v) for v in t)
           for side,C in enumerate([A,B]) for t in C['faces']]
    for r in range(H):
        for i in range(p):
            ci=(i+1)%p
            faces.extend([(('row',r,ci),('row',r,i),('row',r+1,i)),
                          (('row',r,ci),('row',r+1,i),('row',r+1,ci))])
    vertices=sorted({v for t in faces for v in t})
    M=native(vertices,faces)
    return M


def replay(A,B,h,twist):
    p=len(A['ring']);H=h+2*p
    M=assemble(A,B,H,twist);N=assemble(A,B,h,twist)
    def fold(v):
        if v[0]=='cap':return v
        _,r,i=v
        return ('row',r%2,(i+r//2)%p) if r<=2*p else ('row',r-2*p,i)
    def collapse(v):
        if v[0]=='cap':return v
        _,r,i=v
        return ('row',max(0,r-2*p),i)
    assert set(map(fold,M['vertices']))==set(N['vertices'])
    assert all(N['graph'].has_edge(fold(u),fold(v)) for u,v in M['graph'].edges())
    assert all(fold(v)==v for v in M['vertices'] if v[0]=='cap' or v[1]==0)
    assert all(fold(('row',H,i))==('row',h,i) for i in range(p))
    image={frozenset((collapse(u),collapse(v))) for u,v in M['graph'].edges()
           if collapse(u)!=collapse(v)}
    assert image=={frozenset(e) for e in N['graph'].edges()}
    fibres={v:{u for u in M['vertices'] if collapse(u)==v} for v in N['vertices']}
    assert all(nx.is_connected(M['graph'].subgraph(S)) for S in fibres.values())
    assert len(M['vertices'])-len(N['vertices'])==2*p*p
    assert len(M['source'])-len(N['source'])==12*p*p
    assert set(dict(M['graph'].degree()).values())<={5,6}
    assert set(dict(N['graph'].degree()).values())<={5,6}
    return dict(width=p,target_bands=h,source_bands=H,twist=twist,
                source_vertices=len(M['vertices']),target_vertices=len(N['vertices']),
                actual_dart_drop=len(M['source'])-len(N['source']),
                source_degrees=dict(Counter(dict(M['graph'].degree()).values())),
                target_spherical=True,all_source_edges_reconstruct=True,
                complete_caps_fixed=True,connected_fibre_quotient=True)

if __name__=='__main__':
    results=[]
    for name,A,B in [('two-wheel-caps',wheel(5),wheel(5)),
                     ('wheel-and-icosahedral-cap',wheel(5),ico()),
                     ('two-icosahedral-caps',ico(),ico())]:
        for h,twist in [(1,0),(2,2),(5,4)]:
            row=replay(A,B,h,twist);row['source']=name;results.append(row)
    print(json.dumps(dict(status='native arbitrary-cap band replay passed',cases=results,
        scope='Finite native geometry and two maps; no universal annulus extraction or Lean quotient theorem.'),indent=2))
