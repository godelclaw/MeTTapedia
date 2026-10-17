"""Replay the direct far-placement repair on one preserved native source.

The fourteen-case plan is read from its kernel-checked Lean data. Every
move is expanded into actual current maximal components. Native endpoint
admission and this example are program checks, distinct from the general
Lean theorem for the explicitly stated clean source class.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re

from check_branched_constructor_repair import edge, ordered_ports, expanded_layout, insert
from check_l0_hexagon_supplier_obstruction import faces, native
from check_l0_pentagon_trap_extraction import components, proper, stars_of, switched

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
INPUT = HERE/'l0-far-pair-input.json'
RECEIPT = HERE/'l0-far-pair-replay.json'
PLAN = ROOT/'lean/mettapedia/Mettapedia/GraphTheory/FourColor/L0FarPairWindow.lean'


def array(text, name):
    raw = re.search(r'def '+name+r' : Array (?:Nat|Bool) := #\[([^\]]*)\]', text)[1]
    return [x.strip()=='true' if x.strip() in ('true','false') else int(x) for x in raw.split(',')]


def literal_target(old, target, ports, exterior, final, rim):
    kept = {v for e in exterior[:-6] for v in e} | {w for _,w in ports}
    # The exterior endpoint keeps its rotation slot during insertion.
    owners = [target[v][old[v].index(u)] for u,v in ports]
    cycle = [owners[0],None,owners[1],owners[2],owners[3],None,owners[4],owners[5]]
    extra = set(target)-kept-set(owners)
    cycle[1] = next(v for v in extra if cycle[0] in target[v] and cycle[2] in target[v])
    cycle[5] = next(v for v in extra if v!=cycle[1])
    full = dict(zip(exterior[:-6],final[:-6]))
    full.update((edge(owners[i],ports[i][1]),final[-6+i]) for i in range(6))
    full.update((edge(cycle[i],cycle[(i+1)%8]),rim[i]) for i in range(8))
    full[edge(cycle[1],cycle[5])] = rim[8]
    assert set(full)=={edge(v,w) for v,ws in target.items() for w in ws}
    assert all({full[edge(v,w)] for w in ws}=={1,2,3} for v,ws in target.items())
    assert all(full[e]==final[i] for i,e in enumerate(exterior[:-6]))


def replay():
    given = json.loads(INPUT.read_text()); source = HERE/given['source_fixture']
    assert hashlib.sha256(source.read_bytes()).hexdigest()==given['source_sha256']
    raw = json.loads(source.read_text()); old = {int(v):list(ws) for v,ws in raw['smaller_rotation'].items()}
    path = given['path']; ports = ordered_ports(old,path)
    assert ports==list(map(tuple,given['ports']))
    target,_ = insert(old,path,ports,expanded_layout(path,ports))
    endpoints = [native(old),native(target)]
    all_edges = sorted({edge(v,w) for v,ws in old.items() for w in ws})
    colours = dict(zip(all_edges,given['source_tait_edge_word']))
    assert len(given['source_tait_edge_word'])==len(all_edges)
    assert all({colours[edge(v,w)] for w in ws}=={1,2,3} for v,ws in old.items())
    def rotate(d):
        return d[0],old[d[0]][(old[d[0]].index(d[1])+1)%3]
    def following(d):
        return rotate(d)[::-1]
    root = tuple(given['root'])
    a = rotate(root)[::-1]; b = following(a); c = following(b)
    f = rotate(root[::-1])[::-1]; g = following(f); h = following(g)
    x = rotate(rotate(rotate(rotate(g))[::-1])); y = rotate(rotate(x))[::-1]; z = rotate(rotate(y))[::-1]
    bases = [rotate(rotate(root)),a,b,c,rotate(rotate(root[::-1])),f,g,h,x,y,z]
    vertices = [d[0] for d in bases]; assert len(set(vertices))==11
    assert [vertices[i] for i in (6,8,9,10)]==path
    def dart(v,s):
        d = bases[v]
        for _ in range(s): d=rotate(d)
        return d
    source_slots = [(5,2),(3,2),(2,2),(1,2),(7,2),(9,1),(10,1),(10,2),(8,0)]
    q = [dart(v,s) for v,s in source_slots]
    core = set(vertices); outside = set(old)-core
    assert all(v in core and w in outside for v,w in q)
    assert {(v,w) for v in core for w in old[v] if w in outside}==set(q)
    def next_contact(d):
        for _ in range(3*len(core)+1):
            d=rotate(d)
            if d[1] not in core: return d
            d=d[::-1]
        raise AssertionError('source contact orbit does not return')
    assert all(next_contact(q[i])==q[(i+1)%9] for i in range(9))
    fs = faces(old); which = {d:i for i,f in enumerate(fs) for d in f}
    marked = {which[root],which[rotate(root)]}
    assert len(marked)==2 and all(len(fs[i])==5 for i in marked)
    cap = set(vertices[:8]); perimeter = {e for e in all_edges if set(e)<=cap and colours[e] in (1,2)}
    assert len(perimeter)==8
    face_boundary = {e for e in all_edges if (which[e] in marked)!=(which[e[::-1]] in marked)}
    assert face_boundary==perimeter
    # The entire boundary is one actual red/blue component in the source.
    source_incidence = [set(e) for e in all_edges]; source_stars = stars_of(source_incidence)
    source_parts = components(tuple(colours[e] for e in all_edges),(1,2),source_incidence,source_stars)
    assert any({all_edges[i] for i in part}==perimeter for part in source_parts)

    kept = set(old)-set(path)
    exterior = sorted({edge(v,w) for v in kept for w in old[v] if w in kept})+[edge(*p) for p in ports]
    incidence = [set(e)&kept for e in exterior]; stars = stars_of(incidence)
    current = tuple(colours[e] for e in exterior); assert proper(current,stars)
    assert current[-6:]==(2,3,3,2,1,1)
    local = sorted(core-set(path)); local_edges = sorted({edge(v,w) for v in local for w in old[v] if w in local})
    tokens = local_edges+[edge(*d) for d in q[:5]]+[edge(*ports[p]) for p in (0,5)]
    assert len(tokens)==14
    assert tuple(colours[e] for e in tokens)==(2,1,1,3,2,2,1,3,3,3,3,3,2,1)
    r_edges = sorted({edge(v,w) for v in outside for w in old[v] if w in outside})+[edge(*d) for d in q]
    r_inc = [set(e)&outside for e in r_edges]; r_stars = stars_of(r_inc)
    initial_outside = tuple(colours[e] for e in r_edges)
    assert initial_outside[-9:]==(3,3,3,3,3,3,3,2,1)
    r_parts = components(initial_outside,(1,3),r_inc,r_stars)
    mate = list(range(9))
    for part in r_parts:
        touches = [i-len(r_edges)+9 for i in part if i>=len(r_edges)-9]
        assert len(touches) in (0,2)
        if touches:
            a,b=touches;mate[a]=b;mate[b]=a
    for a in range(9):
        for b in range(a+1,9):
            assert not (a<b<mate[a]<mate[b] or b<a<mate[b]<mate[a])
    plan = PLAN.read_text(); codes = array(plan,'mateData'); prepared = array(plan,'preparationData')
    masks = array(plan,'localMasks'); contacts = array(plan,'contactMasks')
    matches = [i for i,n in enumerate(codes) if [n//9**p%9 for p in range(9)]==mate]
    assert len(matches)==1; index=matches[0]
    moves=[]
    def move(pair,part):
        nonlocal current
        # Recompute maximal components at the current complete field.
        assert part in components(current,pair,incidence,stars)
        current=switched(current,pair,part);assert proper(current,stars)
        moves.append({'pair':list(pair),'edges':[list(exterior[e]) for e in sorted(part)],'word':list(current[-6:])})
    if prepared[index]:
        selected = {exterior.index(e) for e in tokens if colours[e] in (1,2)}
        parts=components(current,(1,2),incidence,stars)
        assert selected in parts
        move((1,2),selected)
    now = dict(zip(exterior,current)); assert tuple(now[e] for e in r_edges)==initial_outside
    selected_edges = {tokens[e] for e in range(14) if masks[index]>>e&1}
    for part in r_parts:
        if any(contacts[index]>>(e-len(r_edges)+9)&1 for e in part if e>=len(r_edges)-9):
            selected_edges.update(r_edges[e] for e in part)
    remaining = {exterior.index(e) for e in selected_edges}
    while remaining:
        e=min(remaining);part=next(p for p in components(current,(1,3),incidence,stars) if e in p)
        assert part<=remaining
        move((1,3),part);remaining-=part
    expected = (3,1,3,2,1,2) if prepared[index] else (2,1,1,2,1,1)
    rim = [2,3,2,1,3,2,3,1,1] if prepared[index] else [1,3,2,3,1,3,2,3,2]
    assert current[-6:]==expected
    literal_target(old,target,ports,exterior,current,rim)
    return {'native_endpoints':endpoints,'new_graph_inputs':0,'trace_vertices':vertices,
            'source_path':path,'original_ordered_ports':ports,'all_nine_contacts_exposed':True,
            'source_contact_cycle':q,'marked_faces':sorted(marked),'actual_outside_rp_matching':mate,
            'plan_case':index,'local_preparation':prepared[index],'entire_outside_preserved_by_preparation':True,
            'current_component_moves':moves,'literal_target_reconstructed':True,
            'kernel_geometry_fixture':False,'universal_source_supply_proved':False,
            'input_sha256':hashlib.sha256(INPUT.read_bytes()).hexdigest(),
            'plan_sha256':hashlib.sha256(PLAN.read_bytes()).hexdigest(),
            'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}


def main():
    parser=argparse.ArgumentParser();parser.add_argument('--check',action='store_true');args=parser.parse_args()
    result=replay();encoded=json.dumps(result,indent=2,sort_keys=True)+'\n'
    if args.check: assert RECEIPT.read_text()==encoded,'stale far-pair repair receipt'
    else: RECEIPT.write_text(encoded)
    print('Far-pair repair passed: preserved native source, exact ordered contacts, '
          'actual component exchanges and literal larger-rim reconstruction.')


if __name__=='__main__':main()
