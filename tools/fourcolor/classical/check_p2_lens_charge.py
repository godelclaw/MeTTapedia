"""Read the original discharge rules on preserved P2 overlap disks.

Independent program evidence; no new graph, colouring or class search.
The rule and Fitp definitions are due to Gonthier and Werner, following
Robertson, Sanders, Seymour and Thomas, in Chris Emery's MIT-licensed Lean
port. The licence is retained in lean/fourcolor-classical/LICENSE.
This replay does not prove a Lean equivalence for the program mirror.
"""
from pathlib import Path
from collections import Counter
import argparse
import re
import json
import hashlib

import networkx as nx

from reflection_candidates import parse_part, reflect
from check_p2_relocation_geometry import geometry, sides, component, region
from check_p2_internal_six import dual_rotation, admission_checks
from check_p2_structural_inputs import patterns

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
RECEIPT = HERE / 'p2-lens-charge-measurements.json'


def subset(p, q):
    """The subset branch of Part.cmp for equal-length literal parts."""
    assert len(p) == len(q)
    def contained(a, b):
        a, b = a[-2:], b[-2:]
        return int(b[0]) <= int(a[0]) and int(a[1]) <= int(b[1])
    for (kind, rs), (other, ss) in zip(p, q):
        if kind == other:
            if not all(contained(a,b) for a,b in zip(rs,ss)):
                return False
        elif kind != 'cons' and other == 'cons':
            if not contained('.pr'+kind[-1]*2,ss[0]) or not contained(rs[0],ss[1]):
                return False
        else:
            return False
    return True


def rules():
    path = REPO/'lean/externals/fourcolor/FourColor/Discharge.lean'
    source = path.read_text()
    text = re.sub(r'/\-.*?\-/', '', source, flags=re.S)
    definitions = {}
    for name, body in re.findall(r'def (drule[0-9]+\x27?) : Part :=(.*?)(?=\ndef |\nend Rules)', text, re.S):
        body = body.replace('<|',' ')
        body = re.sub(r'\b(cons8|cons7|cons6|cons|nil)\b', r'Part.\1', body)
        body = re.sub(r'\b(pr[5-9][5-9])\b',r'.\1',body)
        definitions[name] = parse_part(body)
    labels = re.findall(r'drule[0-9]+\x27?', re.search(r'def baseDrules : List Part :=\s*\[([^]]+)\]',source,re.S)[1])
    assert len(definitions) == 37 and len(labels) == 38
    result=[]
    for name in labels:
        part = definitions[name]
        mirror = reflect(part)
        if not subset(part,mirror):
            result.append((name+'R',mirror))
        result.append((name,part))
    assert len(result) == 71
    return result


def charge(rotation, rules):
    g = geometry(rotation)
    labels, faces = g['labels'],g['faces']
    face = {(a,b):(b,rotation[b][(rotation[b].index(a)+1)%3]) for a,b in labels}
    inverse = {b:a for a,b in face.items()}
    def step(d,n):
        for _ in range(n):
            d=face[d]
        return d
    def arity(d):return len(faces[labels[d]])
    def fits(d,part):
        if len(part)!=arity(d):return False
        for kind, rs in part:
            spoke,tail=(rs[0],rs[1:]) if kind=='cons' else ('.pr'+kind[-1]*2,rs)
            observations=[(spoke,arity(d[::-1]))]
            observations += [(r,arity(step(d[::-1],i+2)[::-1])) for i,r in enumerate(tail)]
            for r,n in observations:
                lo,hi=map(int,r[-2:])
                if n<lo or (hi<9 and n>hi):return False
            d=face[d]
        return True
    outgoing={d:sum(fits(inverse[inverse[d]],p) for _,p in rules) for d in face}
    scores={i:10*(6-len(f))+sum(outgoing[d[::-1]]-outgoing[d] for d in f) for i,f in enumerate(faces)}
    assert sum(scores.values())==120
    return g,outgoing,scores


def observe(g, outgoing, scores, chosen, k=None, y=None):
    r=region(g,chosen,k,y)
    assert r['euler_characteristic']==1
    boundary=[(a,b) for f in chosen for a,b in g['faces'][f] if g['labels'][b,a] not in chosen]
    incoming=sum(outgoing[d[::-1]] for d in boundary)
    leaving=sum(outgoing[d] for d in boundary)
    initial=10*r['curvature']
    total=sum(scores[f] for f in chosen)
    assert total==initial+incoming-leaving
    interior=[]
    for f in chosen:
        ball={f}
        for _ in range(2):ball|={w for v in ball for w in g['dual'][v]}
        if ball<=chosen:interior.append(f)
    return dict(faces=sorted(chosen),lengths=r['face_lengths'],curvature=r['curvature'],
      n2=r['n2'],n3=r['n3'],euler_characteristic=r['euler_characteristic'],
      two_simple_boundary_arcs_cover=r.get('two_simple_boundary_arcs_cover'),
      adjacent_pentagon_pairs=r['adjacent_pentagon_pairs'],
      initial=initial,incoming=incoming,outgoing=leaving,total=total,
      positive_hubs=[f for f in chosen if scores[f]>0],
      scores={f:scores[f] for f in sorted(chosen)},
      radius_two_contained_hubs=interior,
      positive_hubs_whose_full_radius_two_is_contained=[f for f in interior if scores[f]>0])


def replay():
    rr=rules()
    raw=json.loads((HERE/'p2-hexagon-free-junction-input.json').read_text())
    tri=nx.Graph(raw['triangulation_edges'])
    assert admission_checks(tri)['admitted']
    assert Counter(dict(tri.degree()).values()) == {5:52,8:20}
    assert all(any(len(p['rotation'][v])==6 for v in p['inner'])
               for p in patterns().values())
    rot, fv=dual_rotation(tri)
    g,out,score=charge(rot,rr)
    # Independent orientation control uses the same rules on the mirror.
    gm,om,sm=charge({v:list(reversed(ns)) for v,ns in rot.items()},rr)
    original_by_set={frozenset(a for a,b in f):score[i] for i,f in enumerate(g['faces'])}
    mirrored_by_set={frozenset(a for a,b in f):sm[i] for i,f in enumerate(gm['faces'])}
    assert original_by_set==mirrored_by_set
    values=raw['vertex_colours']
    assert len(values)==len(tri) and all(0<=c<4 for c in values)
    assert all(values[a]!=values[b] for a,b in tri.edges())
    field=tuple(values[fv[g['labels'][a,b]]]^values[fv[g['labels'][b,a]]] for a,b in g['edges'])
    K=component(field,g,tuple(raw['marked_pair']),raw['marked_component_seed'])
    Y=component(field,g,tuple(raw['exchange_pair']),raw['exchange_component_seed'])
    A=min(sides(g,K),key=lambda s:(len(s),sorted(s)))
    assert K & Y and all(not F<=A for F in sides(g,Y))
    marked_vertices={v for i in K for v in g['edges'][i]}
    exchange_vertices={v for i in Y for v in g['edges'][i]}
    assert exchange_vertices-marked_vertices
    overlaps=[set(z) for F in sides(g,Y) for z in nx.connected_components(g['dual'].subgraph(A&F))]
    rows=[observe(g,out,score,z,K,Y) for z in overlaps]
    assert all(len(row['faces'])==1 and not row['radius_two_contained_hubs'] for row in rows)
    assert all(not row['adjacent_pentagon_pairs'] for row in rows)
    assert any(row['curvature']>0 and row['total']==0 for row in rows)
    assert any(row['total']>0 for row in rows)
    lenses=[row for row in rows if row['two_simple_boundary_arcs_cover']]
    assert len(lenses)==3 and all(row['curvature']==1 and row['total']==0 for row in lenses)
    result=dict(rule_variants=len(rr),global_charge_histogram=dict(Counter(score.values())),
      mirror_charge_readback=True,whole_marked=observe(g,out,score,A),
      overlap_disks=rows,
      charge_formula='Q(D)=10*(6-n2+n3)+incoming(D)-outgoing(D)',
      structural_inputs='same internal-six, minimum-five, no62 saved map',
      original_cubic_vertices=140,original_internal_six=True,original_retained62_absence=True,
      actual_exchange_has_vertex_off_marked_cycle=True,
      failed_local_assertions=[
        'Positive curvature in a two-arc lens forces positive final charge there',
        'Positive marked-side charge forces positive charge in a two-arc lens',
        'Positive final overlap-disk charge forces a P2 site contained in that disk'],
      candidate_radius_two_localization_bridge_proved=False,
      global_minimum=False,trapped=False,canonical_L0_packet=False,
      all_previously_proved_family_exclusions=False,source_colourable=True,
      full_minimum_constrained_progress_refuted=False,P2_proved=False,P2_refuted=False,
      new_Lean=False,
      new_ambient_graphs=0,new_colour_or_class_census=False)
    files=[Path(__file__),HERE/'reflection_candidates.py',
      REPO/'lean/externals/fourcolor/FourColor/Discharge.lean',
      REPO/'lean/externals/fourcolor/FourColor/Part.lean',
      HERE/'p2-hexagon-free-junction-input.json',
      HERE/'check_p2_relocation_geometry.py',HERE/'check_p2_internal_six.py',
      HERE/'check_p2_structural_inputs.py',HERE/'check_branched_constructor_repair.py']
    result['source_sha256']={str(p.relative_to(REPO)):hashlib.sha256(p.read_bytes()).hexdigest() for p in files}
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
    print('P2 lens charge: original-rule balance and mirror control PASS; contained-site supplier fails under structural hypotheses, minimum-constrained progress OPEN.')


if __name__=='__main__':
    main()
