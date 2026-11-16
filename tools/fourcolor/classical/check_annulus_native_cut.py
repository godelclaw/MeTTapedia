#!/usr/bin/env python3
"""Replay actual induced-cut hypotheses and the surviving annulus obstruction."""
from collections import Counter
from pathlib import Path
import json
import networkx as nx

import check_strong_twisted_annulus as band
from check_arbitrary_cap_band import assemble,wheel,ico
from check_boundary_release_core import sphere
from check_flat_transport_defect import translations


def configure(model):
    band.M=model;band.G=model['graph']
    band.E,band.N=translations(model)
    band.backN={b:a for a,b in band.N.items()}
    band.faces={frozenset(t):t for t in model['triangles']}


def native_cells(model,rows):
    """Read the oriented cell premises directly from actual vertex rotations."""
    width=len(rows[0]);stars=model['rings']
    successor={(v,w):star[(j+1)%len(star)]
               for v,star in stars.items() for j,w in enumerate(star)}
    def cells(chart):
        return [triangle for r in range(len(chart)-1) for i in range(width)
                for triangle in [(chart[r][(i+1)%width],chart[r][i],chart[r+1][i]),
                                 (chart[r][(i+1)%width],chart[r+1][i],
                                  chart[r+1][(i+1)%width])]]
    def oriented(chart):
        return all(successor.get((a,c))==b and successor.get((b,a))==c
                   and successor.get((c,b))==a for a,b,c in cells(chart))
    reindexed=False
    if not oriented(rows):
        rows=[[row[(-i-r)%width] for i in range(width)] for r,row in enumerate(rows)]
        reindexed=True
    assert oriented(rows)
    assert len({v for row in rows for v in row})==len(rows)*width
    assert all(model['graph'].has_edge(a,b) and model['graph'].has_edge(b,c)
               and model['graph'].has_edge(c,a) for a,b,c in cells(rows))
    return rows,dict(oriented_triangular_cells=2*(len(rows)-1)*width,
                     complete_cell_corners_checked=6*(len(rows)-1)*width,
                     actual_chart_injective=True,column_chart_reflected=reindexed)


def reading(model,rows):
    G=model['graph'];width=len(rows[0])
    assert len(rows)>=3 and all(len(row)==width for row in rows)
    rows,cells=native_cells(model,rows)
    assert len({v for row in rows for v in row})==len(rows)*width
    removed={v for row in rows[1:-1] for v in row}
    keep=set(G)-removed;boundary=set(rows[0])|set(rows[-1])
    assert len(boundary)==2*width and removed
    J=G.subgraph(keep)
    assert all(G.degree(v)==6 for v in removed)
    assert all(G.degree(v)==J.degree(v)+(2 if v in boundary else 0) for v in keep)
    stars={v:[w for w in model['rings'][v] if w in keep] for v in keep}
    assert all(len(star)>=2 for star in stars.values())
    rho={(v,w):(v,star[(j+1)%len(star)]) for v,star in stars.items() for j,w in enumerate(star)}
    phi={d:rho[(d[1],d[0])] for d in rho}
    unseen=set(phi);faces=[]
    while unseen:
        first=min(unseen);current=first;face=[]
        while current not in face:
            assert current in unseen
            unseen.remove(current);face.append(current);current=phi[current]
        assert current==first
        faces.append(face)
    rings=[]
    for end in [rows[0],rows[-1]]:
        candidates=[f for f in faces if len(f)==width and {d[0] for d in f}==set(end)]
        assert len(candidates)==1
        rings.append(candidates[0])
    for i in range(width):
        assert phi[(rows[0][i],rows[0][(i-1)%width])]==\
            (rows[0][(i-1)%width],rows[0][(i-2)%width])
        assert phi[(rows[-1][i],rows[-1][(i+1)%width])]==\
            (rows[-1][(i+1)%width],rows[-1][(i+2)%width])
    assert rings[0]!=rings[1]
    boundary_darts={d for ring in rings for d in ring}
    assert len(boundary_darts)==2*width
    assert all(phi[phi[phi[d]]]==d for d in phi if d not in boundary_darts)
    assert len(phi)+6==3*len(faces)+2*width
    assert len(phi)+4*width+12==6*len(keep)
    components=list(nx.connected_components(J))
    assert len(components)==2
    assert all(any(set(row)<=C for row in [rows[0],rows[-1]]) for C in components)
    assert all(not C&D for i,C in enumerate(components) for D in components[i+1:])
    assert all(any(u in C and v in C for C in components) for u,v in J.edges())
    return dict(cells=cells,width=width,band_steps=len(rows)-1,removed_vertices=len(removed),
                retained_vertices=len(keep),retained_darts=len(phi),facial_circuits=len(faces),
                complete_boundary_circuits=2,retained_components=2,
                induced_euler_characteristic=len(keep)-J.number_of_edges()+len(faces),
                exact_degree_loss=True,all_removed_six=True,
                every_retained_edge_belongs_to_one_cap=True,
                row_pair_shortening_available=len(rows)>=4)


def straight_cycles(model):
    E,_=translations(model);G=model['graph'];unseen=set(E);result=[]
    for first in sorted(E):
        if first not in unseen:continue
        current=first;row=[];seen=set()
        while current not in seen:
            assert current in unseen
            unseen.remove(current);seen.add(current);row.append(current);current=E[current]
        assert current==first
        if all(G.degree(d[0])==6 for d in row) and len({d[0] for d in row})==len(row):
            result.append(row)
    assert not unseen
    return result


def main():
    checks=[]
    for name,A,B in [('wheels',wheel(5),wheel(5)),('asymmetric',wheel(5),ico())]:
        model=assemble(A,B,4,0)
        rows=[[('row',r,i) for i in range(5)] for r in range(5)]
        checks.append(dict(source=name,reading=reading(model,rows)))
    directory=Path(__file__).resolve().parent
    original=sphere(json.loads((directory/'boundary-release-core-witness.json').read_text()))
    configure(original)
    regular=straight_cycles(original)
    assert len(regular)==6
    rows,_=band.develop(regular[0][0])
    checks.append(dict(source='preserved strong sphere',reading=reading(original,[[d[0] for d in row] for row in rows])))
    residual,shortening=band.shorten(rows,return_model=True)
    assert len(residual['vertices'])==4327
    configure(residual)
    regular=straight_cycles(residual)
    assert len(regular)==2
    residual_checks=[]
    for row in regular:
        rows,events=band.develop(row[0])
        record=reading(residual,[[d[0] for d in row] for row in rows])
        assert record['band_steps']==2 and not record['row_pair_shortening_available']
        assert events==[('back','defect_boundary_included'),('forward','defect_boundary_included')]
        residual_checks.append(record)
    assert Counter(dict(residual['graph'].degree()).values())=={5:12,6:4315}
    shortening.pop('rows')
    print(json.dumps(dict(status='native induced-cut reading and residual replay passed',
                         readings=checks,shortening=shortening,
                         residual=dict(vertices=4327,directed_darts=len(band.E),
                                       exhaustive_regular_simple_cycles=2,readings=residual_checks),
                         failed_implication='Every five/six sphere with more than72 vertices has a simple regular opposite-edge orbit developing at least three triangular-band steps with six-valent interior rows.',
                         scope='The two remaining actual straight cycles are too thin for this operation. Other contacts, non-straight bands, folds and adaptive reductions are undecided. Generic recognition is Lean-proved; these occurrence checks are program evidence.'),indent=2))


if __name__=='__main__':
    main()
