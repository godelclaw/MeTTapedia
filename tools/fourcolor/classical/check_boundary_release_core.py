#!/usr/bin/env python3
"""Replay a physical forced-release obstruction and its two-vertex repair.

The native sphere is generated geometrically. The obstruction's short Lean
proof is connected to literal paths in that sphere. The positive witness is
a polygon programme, not a colouring table: colour the resulting Eulerian
sphere and reconstruct. Optional terminal-subset bounds certify minimality.
"""
import argparse
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations
import json
from pathlib import Path
import re
import networkx as nx

from boundary_release_sphere import construct
from check_supplied_fan_geometry import native, old_edge, three_colour


def sphere(w):
    def cap(p):
        return construct(tuple(p['lengths']), p['bridge'], p['radius'])
    left, right = cap(w['first_cap']), cap(w['second_cap'])
    boundary, other = left['boundary'], right['boundary']
    assert len(boundary) == len(other)
    offset = max(left['graph']) + 1
    mapping = {v: offset+v for v in right['graph'] if v not in set(other)}
    mapping.update({other[(w['shift']+w['reflection']*i) % len(other)]: v
                    for i, v in enumerate(boundary)})
    faces = left['faces'] + [tuple(mapping[v] for v in
        (reversed(t) if w['reflection'] == 1 else t)) for t in right['faces']]
    ids = {v: i for i, v in enumerate(sorted(set(left['graph']) | set(mapping.values())))}
    return native(list(range(len(ids))), [tuple(ids[v] for v in t) for t in faces])


def exterior_field(M, region, anchors):
    outside = set(M['vertices'])-region
    equal = nx.Graph(); equal.add_nodes_from(outside)
    thirds = defaultdict(list)
    for t in M['triangles']:
        if set(t) <= outside:
            for a, b in combinations(t, 2):
                thirds[tuple(sorted((a,b)))].append(next(v for v in t if v not in (a,b)))
    for ends in thirds.values():
        assert len(ends) <= 2
        if len(ends) == 2:
            equal.add_edge(*ends)
    components = list(nx.connected_components(equal))
    assert len(components) == 3
    field = {}
    for part in components:
        hits = [i for i, v in enumerate(anchors) if v in part]
        assert len(hits) == 1
        field.update({v: hits[0] for v in part})
    assert all(field[u] != field[v] for u,v in M['graph'].subgraph(outside).edges())
    return field


def realize(G, S, c, u, a, v, b):
    if a == b and G.has_edge(u,v):
        return 'edge'
    shared = (set(G[u]) & set(G[v]))-S
    if b == 3 and any(c[o] == a for o in shared):
        return 'corner'
    if a == 3 and any(c[o] == b for o in shared):
        return 'reverse_corner'
    if any(c[o] == a and c[p] == b and G.has_edge(o,p)
           for o in set(G[u])-S for p in set(G[v])-S):
        return 'outside_edge'
    raise AssertionError(('Missing actual path', u,a,v,b))


def empty_relation(n, forbidden):
    compatibility = {}; initial = [15]*n
    for u,a,v,b in forbidden:
        if u == v:
            if a == b: initial[u] &= ~(1 << a)
        else:
            compatibility.setdefault((u,v), [15]*4)[a] &= ~(1 << b)
            compatibility.setdefault((v,u), [15]*4)[b] &= ~(1 << a)
    nodes = 0
    def solve(domains):
        nonlocal nodes
        nodes += 1
        while True:
            changed = False
            for (u,v), allowed in compatibility.items():
                keep = sum(1 << a for a in range(4)
                           if domains[u] & (1 << a) and allowed[a] & domains[v])
                if not keep: return False
                if keep != domains[u]: domains[u] = keep; changed = True
            if not changed: break
        choices = [v for v in range(n) if domains[v].bit_count() > 1]
        if not choices: return True
        u = min(choices, key=lambda v: domains[v].bit_count())
        for a in range(4):
            if domains[u] & (1 << a):
                child = domains.copy(); child[u] = 1 << a
                if solve(child): return True
        return False
    assert not solve(initial)
    return nodes


@lru_cache(None)
def triangulations(p):
    if len(p) == 2: return ((),)
    return tuple(((p[0],p[k],p[-1]),)+a+b for k in range(1,len(p)-1)
                 for a in triangulations(p[:k+1]) for b in triangulations(p[k:]))


def polygon_repair(M, w, region, exterior):
    hubs = [v for v,_ in w['polygon_choices']]; selected = set(hubs)
    G = M['graph']; assert len(hubs) == len(selected) > 0
    assert all(not G.has_edge(u,v) for u,v in combinations(selected,2))
    faces = [t for t in M['triangles'] if not selected.intersection(t)]
    meta = [None]*len(faces)
    for v,j in w['polygon_choices']:
        ring = list(reversed(M['rings'][v]))
        for tri in triangulations(tuple(range(len(ring))))[j]:
            faces.append(tuple(ring[i] for i in tri)); meta.append((v,ring))
    def edge_of(f,i,a,b):
        if meta[f] is None: return old_edge(a,b)
        v,ring = meta[f]
        if (ring.index(a)-ring.index(b)) % len(ring) in (1,len(ring)-1):
            return old_edge(a,b)
        return ('fill',v,min(a,b),max(a,b))
    N = native([v for v in M['vertices'] if v not in selected],faces,edge_of)
    assert all(len(ring) % 2 == 0 for ring in N['rings'].values())
    colour = three_colour(N)
    expanded = region | set(w['absorbed_vertices'])
    assert nx.is_connected(G.subgraph(expanded))
    palette = next(p for p in permutations(range(3)) if
                   all(p[colour[v]] == exterior[v] for v in set(G)-expanded-selected))
    colour = {v: 3 if v in selected else palette[colour[v]] for v in G}
    assert all(colour[u] != colour[v] for u,v in G.edges())
    assert all(colour[v] in (exterior[v],3) for v in set(G)-expanded)
    assert len(M['source'])-len(N['source']) == 6*len(selected)
    assert all(old_edge(u,v) in N['edges'] for u,v in G.edges()
               if u not in selected and v not in selected)
    return dict(holes=len(selected), hole_degrees=dict(Counter(G.degree(v) for v in selected)),
                expanded_region=len(expanded), output_vertices=len(N['vertices']),
                actual_dart_drop=6*len(selected), complete_shared_reconstruction=True)


def minimum_bound(M, w, path):
    import numpy as np
    G = M['graph']; terminals = sorted(v for v in G if G.degree(v)==5)
    n, k = len(G), len(terminals)
    d = np.fromfile(path, dtype='<u2').reshape((2**k-1,n)).astype(np.int32)
    for i,t in enumerate(terminals): assert d[(1 << i)-1,t] == 0
    for u,v in G.edges():
        assert (d[:,u] <= d[:,v]+1).all() and (d[:,v] <= d[:,u]+1).all()
    checks = 0
    for mask in range(1,1 << k):
        a = (mask-1) & mask
        while a:
            b = mask ^ a
            if a < b:
                assert (d[mask-1] <= d[a-1]+d[b-1]).all(); checks += n
            a = (a-1) & mask
    T = nx.Graph(); T.add_edges_from(w['minimum_tree'])
    assert nx.is_tree(T) and set(terminals) <= set(T) and set(T) == set(w['region'])
    assert all(G.has_edge(u,v) for u,v in T.edges())
    assert int(d[-1].min()) == T.number_of_edges() == 187
    return dict(status='independent lower inequalities and matching tree passed',
                minimum_connected_vertices=188, split_inequalities=checks)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--minimum-bounds', type=Path)
    parser.add_argument('--write-steiner-input', type=Path)
    args = parser.parse_args()
    directory = Path(__file__).resolve().parent
    w = json.loads((directory/'boundary-release-core-witness.json').read_text())
    M = sphere(w); G = M['graph']; region = set(w['region'])
    assert len(G) == 4539 and Counter(dict(G.degree()).values()) == {5:12,6:4527}
    assert nx.is_connected(G.subgraph(region)) and len(region) == 188
    assert all(v in region or G.degree(v)==6 for v in G)
    c = exterior_field(M,region,w['palette_anchors'])
    source = directory.parents[2]/'lean/fourcolor-classical/MettapediaFourColor/BoundaryReleaseCoreObstruction.lean'
    body = source.read_text().split('def constraints',1)[1].split('def Admitted',1)[0]
    constraints = [tuple(map(int,row)) for row in re.findall(r'\((\d+),(\d+),(\d+),(\d+)\)',body)]
    places = w['core_vertices']; assert len(places)==20 and set(places) <= region
    kinds = Counter(realize(G,region,c,places[u],a,places[v],b) for u,a,v,b in constraints)
    assert len(constraints)==118
    result = dict(status='independent geometry, obstruction and repair passed',
                  vertices=len(G), defects=12, region_vertices=len(region),
                  exterior_unique_up_to_palette=True, core_vertices=len(places),
                  core_constraints=len(constraints), actual_path_types=dict(kinds),
                  independent_search_nodes=empty_relation(len(places),constraints),
                  repair=polygon_repair(M,w,region,c),
                  lean='Finite obstruction and actual-path interpretation; native sphere checked by this program',
                  scope='One specified minimum region fails for every exterior three-colouring; two added original vertices repair it. Universal adaptive supply remains open.')
    if args.minimum_bounds: result['minimality'] = minimum_bound(M,w,args.minimum_bounds)
    if args.write_steiner_input:
        terminals = sorted(v for v in G if G.degree(v)==5)
        args.write_steiner_input.write_text(f'{len(G)} {G.number_of_edges()} {len(terminals)}\n'+
            ' '.join(map(str,terminals))+'\n'+''.join(f'{u} {v}\n' for u,v in G.edges()))
    print(json.dumps(result,indent=2))


if __name__ == '__main__': main()
