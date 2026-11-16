"""Test arbitrary row-pair shortening by compensating the far cap twist."""
import json
from check_arbitrary_cap_band import wheel,ico,assemble


def cap_vertex(C,side,H,twist,v,p):
    if v in C['ring']:
        j=C['ring'].index(v)
        return ('row',0 if side==0 else H,j if side==0 else (twist-j)%p)
    return ('cap',side,v)


def check(A,B,h,p,twist):
    width=len(A['ring']);H=h+2*p
    M=assemble(A,B,H,twist);N=assemble(A,B,h,(twist+p)%width)
    def fold(v):
        if v[0]=='cap':return v
        _,r,i=v
        return ('row',r%2,(i+r//2)%width) if r<=2*p else ('row',r-2*p,(i+p)%width)
    assert all(N['graph'].has_edge(fold(u),fold(v)) for u,v in M['graph'].edges())
    for side,C in enumerate([A,B]):
        for v in C['vertices']:
            assert fold(cap_vertex(C,side,H,twist,v,width))==cap_vertex(C,side,h,twist+p,v,width)
    assert len(M['vertices'])-len(N['vertices'])==2*p*width
    assert len(M['source'])-len(N['source'])==12*p*width
    return dict(width=width,pairs_removed=p,source_bands=H,target_bands=h,source_twist=twist,
                target_twist=(twist+p)%width,source_vertices=len(M['vertices']),
                target_vertices=len(N['vertices']),dart_drop=12*p*width,
                every_cap_vertex_fixed_semantically=True,every_source_edge_reconstructed=True)

results=[]
for name,A,B in [('wheel-wheel',wheel(5),wheel(5)),('wheel-icosahedral',wheel(5),ico()),('icosahedral-icosahedral',ico(),ico())]:
    for h,p,t in [(1,1,0),(2,1,3),(3,2,4),(1,5,1)]:
        row=check(A,B,h,p,t);row['source']=name;results.append(row)
print(json.dumps({'status':'twist-compensated fold passed','cases':results,
                  'scope':'Native finite source and target geometry, complete fixed cap semantics and every source edge; universal annulus supply unproved.'},indent=2))
