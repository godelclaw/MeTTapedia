"""Recognize and shorten actual annuli in the preserved strong native source."""
from pathlib import Path
from collections import Counter
from itertools import combinations
import json
import networkx as nx

from check_boundary_release_core import sphere
from check_supplied_fan_geometry import native
from check_flat_transport_defect import translations


def chart(rows):
    p=len(rows[0]);vertices=[d[0] for row in rows for d in row]
    if len(set(vertices))!=len(vertices):return False,'vertex_identification'
    expected=[]
    for r in range(len(rows)-1):
        for i in range(p):
            ci=(i+1)%p
            expected.extend([(rows[r][ci][0],rows[r][i][0],rows[r+1][i][0]),
                             (rows[r][ci][0],rows[r+1][i][0],rows[r+1][ci][0])])
    if any(frozenset(t) not in faces for t in expected):return False,'nonfacial_cell'
    edges={frozenset(e) for t in expected for e in combinations(t,2)}
    boundary=[{d[0] for d in rows[r]} for r in [0,-1]]
    extras={frozenset(e) for e in G.subgraph(vertices).edges()}-edges
    if any(not any(e<=C for C in boundary) for e in extras):return False,'extra_interior_edge'
    return True,expected


def develop(root):
    row=[];d=tuple(root)
    while d not in row:row.append(d);d=E[d]
    assert d==tuple(root)
    rows=[row];events=[]
    for direction,step in [('back',backN),('forward',N)]:
        for _ in range(30):
            current=rows[0] if direction=='back' else rows[-1]
            new=[step[x] for x in current]
            trial=([new]+rows) if direction=='back' else (rows+[new])
            valid,why=chart(trial)
            if not valid:events.append((direction,why));break
            rows=trial
            if any(G.degree(x[0])!=6 for x in new):
                events.append((direction,'defect_boundary_included'));break
        else:events.append((direction,'limit'))
    return rows,events


def shorten(rows,pairs=1,*,return_model=False):
    width=len(rows[0]);H=len(rows)-1;h=H-2*pairs
    assert h>=1
    valid,bandfaces=chart(rows);assert valid
    interior={d[0] for row in rows[1:-1] for d in row}
    parts=list(nx.connected_components(G.subgraph(set(G)-interior)))
    assert len(parts)==2
    capsets=[]
    for end in [rows[0],rows[-1]]:
        boundary={d[0] for d in end}
        C=next(P for P in parts if boundary<=P)
        fs=[t for t in M['triangles'] if set(t)<=C]
        assert len(C)-G.subgraph(C).number_of_edges()+len(fs)==1
        incidence=Counter(frozenset(e) for t in fs for e in combinations(t,2))
        assert set(incidence)=={frozenset(e) for e in G.subgraph(C).edges()}
        assert set(incidence.values())<={1,2}
        actual={e for e,n in incidence.items() if n==1}
        ring={frozenset((end[i][0],end[(i+1)%width][0])) for i in range(width)}
        assert actual==ring
        assert nx.is_biconnected(G.subgraph(C))
        cap_rotation(C,fs,incidence,boundary)
        capsets.append(C)
    assert not capsets[0]&capsets[1]
    targetrows=[[d[0] for d in row] for row in rows[:h]]
    targetrows.append([rows[-1][(i-pairs)%width][0] for i in range(width)])
    remove={frozenset(t) for t in bandfaces}
    kept=[t for t in M['triangles'] if frozenset(t) not in remove]
    first=bandfaces[0];actual=faces[frozenset(first)]
    positive=any(first==actual[j:]+actual[:j] for j in range(3))
    newfaces=[]
    for r in range(h):
        for i in range(width):
            ci=(i+1)%width
            newfaces.extend([(targetrows[r][ci],targetrows[r][i],targetrows[r+1][i]),
                             (targetrows[r][ci],targetrows[r+1][i],targetrows[r+1][ci])])
    if not positive:newfaces=[tuple(reversed(t)) for t in newfaces]
    target=native(sorted({v for t in kept+newfaces for v in t}),kept+newfaces)
    position={d[0]:(r,i) for r,row in enumerate(rows) for i,d in enumerate(row)}
    def fold(v):
        if v in capsets[0] or v in capsets[1]:return v
        r,i=position[v]
        if r<=2*pairs:s,j=r%2,(i+r//2)%width
        else:s,j=r-2*pairs,(i+pairs)%width
        return targetrows[s][j]
    assert all(target['graph'].has_edge(fold(u),fold(v)) for u,v in G.edges())
    assert all(fold(v)==v for C in capsets for v in C)
    assert len(M['vertices'])-len(target['vertices'])==2*pairs*width
    assert len(M['source'])-len(target['source'])==12*pairs*width
    assert set(dict(target['graph'].degree()).values())<={5,6}
    receipt=dict(width=width,source_bands=H,target_bands=h,pairs_removed=pairs,
                cap_vertices=[len(C) for C in capsets],source_vertices=len(G),
                target_vertices=len(target['vertices']),dart_drop=12*pairs*width,
                all_source_edges_reconstruct=True,every_actual_cap_vertex_fixed=True,
                target_native_spherical=True,target_degrees=dict(Counter(dict(target['graph'].degree()).values())),
                rows=[[d[0] for d in row] for row in rows])
    return (target,receipt) if return_model else receipt


def cap_rotation(vertices,inside,incidence,boundary):
    outer_edges=[(b,a) for t in inside for a,b in zip(t,t[1:]+t[:1])
                 if incidence[frozenset((a,b))]==1]
    nxt=dict(outer_edges)
    assert len(nxt)==len(boundary)
    outer=[min(nxt)]
    while nxt[outer[-1]]!=outer[0]:
        assert nxt[outer[-1]] not in outer
        outer.append(nxt[outer[-1]])
    assert set(outer)==boundary
    cells=inside+[tuple(outer)]
    phi={(f[j],f[(j+1)%len(f)]):(f[(j+1)%len(f)],f[(j+2)%len(f)])
         for f in cells for j in range(len(f))}
    assert len(phi)==sum(map(len,cells))
    assert all((b,a) in phi for a,b in phi)
    rho={d:phi[(d[1],d[0])] for d in phi}
    for v in vertices:
        old=[u for u in M['rings'][v] if u in vertices]
        assert len(old)>=2
        assert all(rho[(v,u)]==(v,old[(j+1)%len(old)]) for j,u in enumerate(old))


def main():
    global M,G,E,N,backN,faces
    directory=Path(__file__).resolve().parent
    witness=json.loads((directory/'boundary-release-core-witness.json').read_text())
    M=sphere(witness);G=M['graph'];E,N=translations(M);backN={b:a for a,b in N.items()}
    assert len(G)==4539 and Counter(dict(G.degree()).values())=={5:12,6:4527}
    faces={frozenset(t):t for t in M['triangles']}
    unseen=set(E);cycles=[]
    for root in sorted(E):
        if root not in unseen:continue
        row=[];visited=set();d=root
        while d not in visited:
            assert d in unseen
            unseen.remove(d);visited.add(d);row.append(d);d=E[d]
        assert d==root
        cycles.append(dict(root=root,period=len(row),
                           regular=all(G.degree(q[0])==6 for q in row),
                           source_simple=len({q[0] for q in row})==len(row)))
    assert not unseen
    records=[]
    for item in cycles:
        if not item['regular'] or not item['source_simple']:continue
        rows,events=develop(item['root'])
        record=dict(root=item['root'],width=len(rows[0]),rows_developed=len(rows),events=events)
        if len(rows)>=4:
            result=shorten(rows)
            result.pop('rows')
            record['shortening']=result
        records.append(record)
    assert records and all('shortening' in r for r in records)
    print(json.dumps(dict(status='native strong-source twisted annulus replay passed',
                          source_vertices=len(G),all_directed_darts=len(E),
                          straight_cycles=len(cycles),regular_simple_cycles=len(records),
                          cases=records,
                          scope='Program-checked occurrence, induced cap rotations and strict '                                'native shortening; universal chart supply and large-source '                                'Lean recognition are not asserted.'),indent=2))


if __name__=='__main__':
    main()
