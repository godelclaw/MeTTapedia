#!/usr/bin/env python3
"""Test complete cut-open repairs and restricted replacement languages.

The literal twelve-vertex patch is read from complete ambient stars, with
both core chords and all eight ports. The specified six-vertex path
replacement preserves every original exterior star, edge and chord. Every
proper smaller colouring is tested using the same evolving exterior.
The patch follows Brinkmann, Goedgebeur and McKay, arXiv:1207.7010v2,
Figures 1 and 2, and Hasheminezhad, Fleischner and McKay (2008).

The noncrossing game deliberately forgets correlations among the three
colour pairs. Failure there is not a physical counterexample. The forest
and single-cycle tests cover only their stated syntax. No universal repair,
unbounded geometric supply or catalogue reduction is claimed.
"""
from collections import Counter, deque
from itertools import permutations, product
from pathlib import Path
import argparse
import hashlib
import json
import re
import time
from check_branched_boundary_game import run as boundary_game, b00_extends
from check_branched_smaller_tangles import run as smaller_tangles

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]

from check_branched_constructor_repair import (
    class_check, rotation_hash, ordered_ports, expanded_layout, data,
    enumerate_fields, extension, old_path_field, moves, repair_and_reconstruct,
)
from check_branched_corner_supply import identify

START = (0,1,2,3,4,5,6,7,8,9,10,11,2,3)
FINISH = (1,2,3,4,5,6,7,8,9,10,11,0,10,7)
PORT_VERTEX = (0,1,4,5,6,8,9,11)
STARS = ((23,0,28),(1,2,29),(3,24,4),(5,26,6),(7,8,30),(9,10,31),
         (11,12,32),(13,27,14),(15,16,33),(17,18,34),(19,25,20),(21,22,35))
OWNER = (5,4,1,0,0,2,3,5)
OLD_STARS = ((('v',1),('p',3),('p',4)),
             (('v',0),('v',2),('p',2)),
             (('v',1),('p',5),('v',3)),
             (('p',6),('v',4),('v',2)),
             (('v',3),('v',5),('p',1)),
             (('p',0),('v',4),('p',7)))


def literal_patch_fidelity():
    source=ROOT/'lean/mettapedia/Mettapedia/GraphTheory/FourColor/FullereneB00ColourContract.lean'
    text=source.read_text()
    for name,expected in [('start',START),('finish',FINISH),('portVertex',PORT_VERTEX)]:
        match=re.search(r'def '+name+r'\b[^\n]*:= !\[([0-9,]+)\]',text)
        assert match and tuple(map(int,match.group(1).split(',')))==expected
    stars=text[text.index('def star '):text.index('def slot ')]
    codes=[]
    for interior,side,port in re.findall(r'\.inl \((\d+),(true|false)\)|\.inr (\d+)',stars):
        codes.append(2*int(interior)+(side=='true') if interior else 28+int(port))
    assert tuple(codes)==sum(STARS,())
    positions=tuple(PORT_VERTEX);chords=((2,10),(3,7),(7,3),(10,2))
    for word in product((1,2,3),repeat=8):
        assert b00_extends(word)==(extension(word,positions,chords,12) is not None)
    return hashlib.sha256(text.encode()).hexdigest()


def piece(mirror=False):
    rho = [None]*36
    for star in STARS:
        for i,d in enumerate(star):
            rho[d] = star[(i+(-1 if mirror else 1))%3]
    vertex = [v for e in range(14) for v in (START[e],FINISH[e])]+list(PORT_VERTEX)
    return dict(interior=28,boundary=8,vertex=vertex,rho=rho,
                alpha=[d^1 for d in range(28)]+list(range(28,36)))


def replace(rotation,inside,reading,mirror):
    path = tuple(range(max(rotation)+1,max(rotation)+7))
    ports = reading['ordered_ports']
    result = {v:list(ns) for v,ns in rotation.items() if v not in inside}
    for i,(v,w) in enumerate(ports):
        result[w][result[w].index(v)] = path[OWNER[i]]
    for i,star in enumerate(OLD_STARS):
        ns = [path[n] if tag=='v' else ports[n][1] for tag,n in star]
        result[path[i]] = ns if mirror else ns[::-1]
    return result,path


def recognized(rotation):
    _,faces,labels = class_check(rotation)
    seen=set()
    result=[]
    for face in faces:
        if len(face)!=6:
            continue
        for offset in range(6):
            first=faces[labels[face[offset][::-1]]]
            second=faces[labels[face[(offset+2)%6][::-1]]]
            if len(first)!=5 or len(second)!=5:
                continue
            inside={v for f in (face,first,second) for v,w in f}
            if len(inside)!=12 or frozenset(inside) in seen:
                continue
            for mirror in (False,True):
                reading=identify(rotation,inside,piece(mirror))
                if reading is None:
                    continue
                seen.add(frozenset(inside))
                smaller,path=replace(rotation,inside,reading,mirror)
                try:
                    _,small_faces,_=class_check(smaller)
                except AssertionError:
                    result.append(dict(inside=sorted(inside),mirror=mirror,reading=reading,
                                       geometry='invalid-smaller',smaller=smaller,path=path))
                    break
                expected=Counter(map(len,faces));expected[6]-=3
                actual=Counter(map(len,small_faces))
                status='fullerene' if +expected==actual else 'short-or-other-face'
                op=ordered_ports(smaller,path)
                assert op is not None
                assert {w for _,w in op} <= set(smaller)
                result.append(dict(inside=sorted(inside),mirror=mirror,reading=reading,
                                   geometry=status,smaller=smaller,path=path,
                                   ordered_ports=op,layout=expanded_layout(path,op),
                                   smaller_faces=dict(actual),smaller_hash=rotation_hash(smaller)))
                break
    return result



def audit_replacement(rotation,site):
    smaller=site['smaller'];path=site['path']
    reading=site['reading'];vertices=reading['vertices']
    ports=[(path[OWNER[p]],w) for p,(v,w) in enumerate(reading['ordered_ports'])]
    layout=(12,list(PORT_VERTEX),{2:10,10:2,3:7,7:3})
    retained,edges,incidence,fixed=data(smaller,path,ports)
    states=enumerate_fields(incidence,fixed,len(edges)+8)
    good={s for s in states if extension(s[-8:],tuple(layout[1]),tuple(sorted(layout[2].items())),12) is not None}
    permitted={s for s in states if old_path_field(path,ports,s[-8:]) is not None}
    ranks=dict.fromkeys(good,0);queue=deque(sorted(good))
    while queue:
        s=queue.popleft()
        for following,pair,component,rename in moves(s,retained,edges,ports,fixed):
            assert following in states
            if following not in ranks:
                ranks[following]=ranks[s]+1;queue.append(following)
    failed=sorted(permitted-ranks.keys())
    record=dict(inside=site['inside'],mirror=site['mirror'],smaller_vertices=len(smaller),
                smaller_geometry=site['geometry'],smaller_hash=rotation_hash(smaller),
                smaller_face_counts=site['smaller_faces'],
                normalized_exterior_fields=len(states),native_patch_extensions=len(good),
                proper_smaller_fields=len(permitted),
                proper_smaller_fields_including_six_palettes=6*len(permitted),
                physical_attractor_fields=len(ranks),unrepaired_smaller_fields=len(failed),
                switch_counts=dict(Counter(ranks[s] for s in permitted if s in ranks)),
                original_exterior_edges_retained=True,closed_components_included=True,
                current_components_recomputed=True)
    if failed:
        record['failed_exterior_field']=failed[0]
        record['outside_edges']=edges
        record['ordered_old_ports']=ports
    else:
        for s in sorted(permitted):
            for palette in permutations((1,2,3)):
                repair_and_reconstruct(smaller,rotation,vertices,path,ports,layout,
                                       retained,edges,fixed,s,ranks,
                                       dict(zip((1,2,3),palette)))
    return record


def replay():
    patch_hash=literal_patch_fidelity()
    reports=[]
    for case in json.loads((HERE/'stopped-row-command-inputs.json').read_text())['cases']:
        rotation={v:list(map(int,row.split(','))) for v,row in enumerate(case['source_rotation'].split(';'))}
        assert hashlib.sha256(case['source_rotation'].encode()).hexdigest()==case['source_rotation_sha256']
        sites=recognized(rotation)
        report=dict(case=case['id'],source_vertices=len(rotation),source_hash=rotation_hash(rotation),
                    recognized_sites=len(sites),sites=[])
        reports.append(report)
        for site in sites:
            if site['geometry']!='invalid-smaller':
                report['sites'].append(audit_replacement(rotation,site))
        report['class_outcomes']=dict(Counter(s['geometry'] for s in sites))
        report['labelled_site_colouring_applications']=sum(
            s['proper_smaller_fields_including_six_palettes'] for s in report['sites'])
        report['unrepaired_smaller_fields']=sum(s['unrepaired_smaller_fields'] for s in report['sites'])
    games=[boundary_game(False),boundary_game(True)]
    owners=(5,4,1,0,0,2,3,5)
    old_words=[w for w in product((1,2,3),repeat=8)
               if old_path_field(tuple(range(6)),list(zip(owners,range(8))),w) is not None]
    assert len(old_words)==192
    for game in games:
        bad=set(map(tuple,game.pop('unresolved_words_list')))
        game['proper_old_path_words']=len(old_words)
        game['proper_old_path_words_winning']=sum(w not in bad for w in old_words)
        game['proper_old_path_words_directly_extending']=sum(b00_extends(w) for w in old_words)
    scripts=['check_branched_contextual_repair.py','check_branched_boundary_game.py',
             'check_branched_smaller_tangles.py','check_branched_constructor_repair.py',
             'check_branched_corner_supply.py','check_stopped_residual_corridor.py']
    return dict(
        scope='Independent finite program tests. Universal contextual repair and unbounded geometric supply remain unproved.',
        patch_source='Brinkmann, Goedgebeur and McKay, The Generation of Fullerenes, arXiv:1207.7010v2, Figures 1 and 2; Hasheminezhad, Fleischner and McKay (2008).',
        patch_source_url='https://arxiv.org/abs/1207.7010v2',
        literal_operation='Replace the recognized twelve-vertex two-chord patch by the specified six-vertex path; preserve every exterior edge and rotation slot.',
        physical_controls=reports,
        boundary_games=games,
        repair_free_smaller_tangle_syntax=smaller_tangles(),
        scripts_sha256={name:hashlib.sha256((HERE/name).read_bytes()).hexdigest() for name in scripts},
        literal_patch_source_sha256=patch_hash,
        literal_patch_fidelity='Complete dart-star arrays match the Lean source; all 6,561 nonzero boundary words agree in two independent extension procedures.',
        application_count_scope='Labelled occurrence and colouring applications, including six palettes; different occurrences can overlap.',
        retained_obligations=[
            'Universal cut-open repair on an independently recognized larger family.',
            'Geometric supply or a certified alternative on the residual control.',
            'Class-preserving subsequent progress or a native terminal.',
            'Kernel certification and integration of a larger coverage branch.',
        ],
        catalogue_entries_removed=0,
        original_certificate_dependencies_removed=0,
    )


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check',action='store_true')
    args=parser.parse_args()
    if not __debug__:
        raise SystemExit('Run without Python optimization: assertions are replay checks.')
    start=time.monotonic()
    result=json.loads(json.dumps(replay()))
    receipt=HERE/'branched-contextual-repair-replay.json'
    if args.check:
        assert result==json.loads(receipt.read_text())
    else:
        receipt.write_text(json.dumps(result,indent=2)+'\n')
    for control in result['physical_controls']:
        print(control['case'],control['recognized_sites'],'sites;',
              control['labelled_site_colouring_applications'],'colouring applications;',
              control['unrepaired_smaller_fields'],'unrepaired')
    syntax=result['repair_free_smaller_tangle_syntax']
    print('Repair-free syntax:',syntax['forest_candidates'],'forests,',
          syntax['single_cycle_candidates'],'single-cycle candidates,',
          syntax['universal_fixed_boundary_replacements'],'universal fixed-boundary repairs')
    print('Replay seconds:',round(time.monotonic()-start,3))


if __name__=='__main__':
    main()
