#!/usr/bin/env python3
"""Exact native replay of supplied fan fillings and one separated-defect obstruction.

The universal antiprism/cylinder laws and the abstract obstruction are Lean
proofs. These independent finite replays construct rotations, preserve edge
identity, check strict dart decrease, and reconstruct complete colourings.
No search solver or classical Four Colour result is used.
"""
from collections import Counter, defaultdict
from itertools import combinations
import argparse
import json
from pathlib import Path
import networkx as nx

def capped_antiprism(n):
    a = lambda i: 2 + i % n
    b = lambda i: 2 + n + i % n
    faces = []
    for i in range(n):
        faces += [(0, a(i), a(i+1)), (a(i+1), a(i), b(i)),
                  (a(i+1), b(i), b(i+1)), (1, b(i+1), b(i))]
    return list(range(2*n+2)), faces

def old_edge(a, b):
    return ('old', min(a, b), max(a, b))

def native(vertices, triangles, edge_of=None):
    """Build all darts, involution and face permutation with exact edge identity."""
    edge_of = edge_of or (lambda f, i, a, b: old_edge(a,b))
    edges = {}
    phi = {}
    source = {}
    for f, tri in enumerate(triangles):
        assert len(set(tri)) == 3
        darts = []
        for i, a in enumerate(tri):
            b = tri[(i+1)%3]
            edge = edge_of(f, i, a, b)
            ends = tuple(sorted((a,b)))
            assert edge not in edges or edges[edge] == ends
            edges[edge] = ends
            dart = (edge, a == ends[1])
            assert dart not in source
            source[dart] = a
            darts.append(dart)
        phi.update({darts[i]: darts[(i+1)%3] for i in range(3)})
    alpha = lambda d: (d[0], not d[1])
    assert all(alpha(d) in phi for d in phi)
    rho = {d: phi[alpha(d)] for d in phi}
    assert all(source[d] == source[rho[d]] for d in rho)
    by_v = defaultdict(set)
    for d,v in source.items(): by_v[v].add(d)
    assert set(vertices) == set(by_v)
    rings = {}
    for v,ds in by_v.items():
        start = min(ds, key=repr)
        order, d = [], start
        while d not in order:
            order.append(d); d = rho[d]
        assert d == start and set(order) == ds
        rings[v] = [source[alpha(x)] for x in order]
    G = nx.Graph()
    G.add_nodes_from(vertices); G.add_edges_from(edges.values())
    assert nx.is_connected(G)
    assert len(vertices) - len(edges) + len(triangles) == 2
    return dict(vertices=vertices, triangles=triangles, edges=edges,
                source=source, phi=phi, rho=rho, rings=rings, graph=G)

def fill(M, selected):
    G=M['graph']; S=set(selected)
    assert S and all(not G.has_edge(u,v) for u,v in combinations(S,2))
    triangles=[t for t in M['triangles'] if not S.intersection(t)]
    ids=[None]*len(triangles)
    for v,j in selected.items():
        # The rho-order is opposite the oriented triangular face boundary.
        ring=M['rings'][v]
        d=len(ring)
        assert d in (5,6) and len(set(ring))==d
        r=[ring[(j-i)%d] for i in range(d)]
        for i in range(1,d-1):
            triangles.append((r[0],r[i],r[i+1]));ids.append((v,r))
    def edge_of(f,i,a,b):
        info=ids[f]
        if info is None: return old_edge(a,b)
        v,r=info
        if (r.index(a)-r.index(b))%len(r) in (1,len(r)-1): return old_edge(a,b)
        assert a==r[0] or b==r[0]
        return ('fill',v,min(a,b),max(a,b))
    N=native([v for v in M['vertices'] if v not in S],triangles,edge_of)
    expected=Counter({v:len(M['rings'][v]) for v in N['vertices']})
    for v,j in selected.items():
        r=M['rings'][v];d=len(r)
        for u in r: expected[u]-=1
        for u in (r[(j+k)%d] for k in range(2,d-1)):
            expected[u]+=1;expected[r[j]]+=1
    assert all(len(N['rings'][v])==expected[v] for v in N['vertices'])
    assert all(len(N['rings'][v])%2==0 for v in N['vertices'])
    assert len(M['source'])-len(N['source'])==6*len(S)
    assert set(G.subgraph(N['vertices']).edges()) <= set(N['graph'].edges()) or all(
        N['graph'].has_edge(u,v) for u,v in G.edges() if u not in S and v not in S)
    return N

def three_colour(N):
    # Propagate the unique colouring of an even triangular sphere.
    faces=N['triangles']; C=dict(zip(faces[0],range(3)))
    todo=set(range(1,len(faces)))
    while todo:
        progress=False
        for i in list(todo):
            tri=faces[i];known=[v for v in tri if v in C]
            if len(known)<2: continue
            assert len({C[v] for v in known})==len(known)
            for v in tri:
                if v not in C: C[v]=({0,1,2}-{C[u] for u in known}).pop()
            todo.remove(i);progress=True
        assert progress
    assert set(C)==set(N['vertices'])
    assert all(C[u]!=C[v] for u,v in N['graph'].edges())
    return C

def capped_cylinder(n,height):
    assert n>=5 and height>=2
    v=lambda r,i:2+r*n+i%n
    faces=[]
    for i in range(n):
        faces += [(0,v(0,i),v(0,i+1)),(1,v(height-1,i+1),v(height-1,i))]
    for r in range(height-1):
        for i in range(n):
            faces += [(v(r,i+1),v(r,i),v(r+1,i)),
                      (v(r,i+1),v(r+1,i),v(r+1,i+1))]
    return list(range(2+n*height)),faces

def refine(vertices,faces,f):
    assert f>=1
    ids={}
    def vertex(t,i,j):
        weights={t[0]:i,t[1]:j,t[2]:f-i-j}
        key=tuple(sorted((v,w) for v,w in weights.items() if w))
        if key not in ids:ids[key]=len(ids)
        return ids[key]
    out=[]
    for t in faces:
        for i in range(f):
            for j in range(f-i):
                out.append((vertex(t,i,j),vertex(t,i+1,j),vertex(t,i,j+1)))
                if i+j<f-1:
                    out.append((vertex(t,i+1,j),vertex(t,i+1,j+1),vertex(t,i,j+1)))
    return list(range(len(ids))),out,ids

def intrinsic(M):
    G=M['graph'];face_sets={frozenset(t) for t in M['triangles']}
    triangles={frozenset((u,v,w)) for u,v in G.edges()
               for w in set(G[u])&set(G[v])}
    assert triangles==face_sets
    return {'vertices':len(G),'edges':len(M['edges']),'faces':len(M['triangles']),
            'degree_counts':dict(Counter(dict(G.degree()).values())),
            'nonfacial_triangles':0}

def verify_roots(M, roots):
    selected = {v:M['rings'][v].index(root) for v,root in roots.items()}
    N = fill(M,selected)
    C = three_colour(N)
    C.update({v:3 for v in selected})
    assert all(C[u] != C[v] for u,v in M['graph'].edges())
    return {'selected_vertices':len(selected),
            'selected_degrees':dict(Counter(len(M['rings'][v]) for v in selected)),
            'output_vertices':len(N['vertices']),
            'actual_darts_removed':len(M['source'])-len(N['source']),
            'native_output_sphere':True,'complete_colouring_reconstructed':True}


def replay():
    results=[]
    for n in (5,6,9,10,31,50):
        M=native(*capped_antiprism(n))
        a=lambda i:2+i%n
        b=lambda i:2+n+i%n
        if n%2==0:
            roots={a(i):b(i-1) for i in range(0,n,2)}
        else:
            roots={a(1):a(2),b(2):b(3),b(n-1):a(0)}
            roots.update({a(i):b(i-1) for i in range(5,n-1,2)})
        results.append({'family':'capped-antiprism','rim':n,
                        **intrinsic(M),**verify_roots(M,roots)})
    for height in (2,3,8,23):
        M=native(*capped_cylinder(6,height))
        roots={2:0,5:0,2+6*(height-1)+1:1,2+6*(height-1)+4:1}
        results.append({'family':'six-column-cylinder','height':height,
                        **intrinsic(M),**verify_roots(M,roots)})
    vertices,faces,_=refine(*capped_antiprism(5),3)
    M=native(vertices,faces)
    S=[v for v in vertices if len(M['rings'][v])==5]
    assert len(S)==12
    assert all(len(M['rings'][v]) in (5,6) for v in vertices)
    for v in S:
        assert all(len(M['rings'][u])==6 for u in M['rings'][v])
        for w in S:
            if w!=v:
                assert not set(M['rings'][v]).intersection(M['rings'][w])
                assert not M['graph'].has_edge(v,w)
    # Every nonempty pentagon-only choice flips an even neighbour that no
    # other eligible centre can change. Empty choice leaves twelve odd vertices.
    residual={'family':'frequency-three-icosahedral-refinement',**intrinsic(M),
              'pentagon_only_supply_refuted':True,
              'reason':'disjoint eligible stars cannot cancel their even-boundary parity flips'}
    # One fixed geometric witness for the permitted pentagonal/hexagonal
    # revision. It establishes this example only, not universal supply.
    roots={0: 21, 3: 7, 9: 69, 10: 11, 13: 11, 19: 15, 23: 22, 27: 81, 28: 36, 31: 32, 35: 30, 41: 24, 44: 39, 46: 47, 49: 47, 53: 38, 55: 56, 58: 59, 67: 51, 71: 60, 73: 80, 76: 77, 79: 81, 84: 78, 87: 82, 91: 80}
    residual['mixed_hole_witness']=verify_roots(M,roots)
    return {'status':'program-checked','families':results,'residual':residual}


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path)
    args=parser.parse_args()
    report=replay()
    payload=json.dumps(report,indent=2)+'\n'
    if args.output:
        args.output.write_text(payload)
    print(payload,end='')
