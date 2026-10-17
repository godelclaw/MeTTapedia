"""Replay one native L0 site outside adjacent-pentagon source recognition.

The kernel checks the saved source's literal rotation, actual face orbits,
absence of adjacent pentagons and a proper source field. This independent
replay checks both native endpoints, the ordered six-port operation and a
legal current-component repair. It neither enumerates Kempe classes nor
refutes source supply under hypothetical permanent blocking.
"""
from pathlib import Path
from collections import Counter
import argparse
import hashlib
import json
import re

from check_branched_constructor_repair import edge, expanded_layout, insert, ordered_ports, old_path_field
from check_l0_hexagon_supplier_obstruction import faces, native
from check_l0_pentagon_trap_extraction import components, proper, stars_of, switched
from check_l0_two_phase_selection import ready, rim_colours

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
LEAN = REPO/'lean/mettapedia/Mettapedia/GraphTheory/FourColor'
INPUT = HERE/'l0-isolated-pentagon-source-input.json'
RECEIPT = HERE/'l0-isolated-pentagon-source-replay.json'


def byte_word(text, name):
    match = re.search(r'def '+re.escape(name)+r' : ByteArray := ByteArray\.mk #\[(.*?)\]', text, re.S)
    assert match is not None, name
    return [int(x) for x in re.findall(r'\d+', match[1])]


def replay():
    given = json.loads(INPUT.read_text())
    source = HERE/given['source_fixture']
    assert hashlib.sha256(source.read_bytes()).hexdigest() == given['source_sha256']
    case = next(m for m in json.loads(source.read_text())['maps'] if m['id'] == given['source_id'])
    old = {i: list(map(int, row.split(','))) for i, row in enumerate(case['rotation'].split(';'))}
    path = given['path']
    ports = list(map(tuple, given['ports']))
    assert len(set(path)) == len(path) == 4
    assert {edge(v,w) for v in path for w in old[v] if w in path} == {
        edge(v,w) for v,w in zip(path,path[1:])}
    assert ordered_ports(old,path) == ports
    assert [path.index(v) for v,w in ports] == [0,2,3,3,1,0]
    layout = expanded_layout(path,ports)
    assert layout == (8,[0,2,3,4,6,7],{1:5,5:1})
    target, ring = insert(old,path,ports,layout)
    endpoints = [native(old),native(target)]
    assert [e['vertices'] for e in endpoints] == [78,82]

    walks = faces(old)
    labels = {d:i for i,f in enumerate(walks) for d in f}
    assert len(walks) == 41 and Counter(map(len,walks)) == {5:12,6:29}
    assert all(not(len(walks[labels[v,w]]) == len(walks[labels[w,v]]) == 5)
               for v,ws in old.items() for w in ws)
    sectors = [labels[p] for p in ports]
    assert len(set(sectors)) == 6
    assert [len(walks[f]) for f in sectors] == [5,6,6,5,6,6]

    # Bind the observation to the existing kernel-decoded rotation,
    # including its exact cyclic order and sorted edge identities.
    old_proof = LEAN/'DualTruncateResidualCertificate3.lean'
    old_text = old_proof.read_text().split('-- target rotation SHA-256:')[0]
    encoded = []
    for match in re.finditer(r'def sourceNeighboursPage\d+ : ByteArray := ByteArray\.mk #\[(.*?)\]',old_text,re.S):
        encoded += [int(x) for x in re.findall(r'\d+',match[1])]
    decoded = [encoded[i]+256*encoded[i+1] for i in range(0,len(encoded),2)]
    assert decoded == [w for ws in old.values() for w in ws]
    assert hashlib.sha256(case['rotation'].encode()).hexdigest() in old_text

    proof = LEAN/'L0IsolatedPentagonSource.lean'
    text = proof.read_text()
    darts = [(v,w) for v,ws in old.items() for w in ws]
    numbers = {d:i for i,d in enumerate(darts)}
    offsets = {d:(len(f)-i)%len(f) for f in walks for i,d in enumerate(f)}
    assert byte_word(text,'labelsWord') == [labels[d] for d in darts]
    assert byte_word(text,'representativesWord') == [numbers[f[0]] for f in walks]
    assert byte_word(text,'offsetsWord') == [offsets[d] for d in darts]
    assert byte_word(text,'sizesWord') == list(map(len,walks))
    assert byte_word(text,'sourceFieldWord') == given['source_tait_edge_word']

    edges = sorted({edge(v,w) for v,ws in old.items() for w in ws})
    full = dict(zip(edges,given['source_tait_edge_word']))
    assert len(full) == len(edges) == 117
    assert all({full[edge(v,w)] for w in ws} == {1,2,3} for v,ws in old.items())
    kept = set(old)-set(path)
    interior = sorted({edge(v,w) for v in kept for w in old[v] if w in kept})
    exterior = interior+[edge(*p) for p in ports]
    incidence = [set(e)&kept for e in exterior]
    stars = stars_of(incidence)
    initial = tuple(full[e] for e in exterior)
    assert initial[-6:] == tuple(given['initial_word']) == (2,3,3,2,1,1)
    assert old_path_field(path,ports,initial[-6:]) == {
        e:full[e] for e in edges if set(e) <= set(path)}
    assert proper(initial,stars) and not ready(initial[-6:])
    current = initial
    for command in given['actual_repair']:
        pair = tuple(command['pair'])
        chosen = frozenset(command['component_edge_indices'])
        assert chosen in components(current,pair,incidence,stars)
        current = switched(current,pair,chosen)
        assert proper(current,stars)
    assert len(given['actual_repair']) == 1
    assert current[-6:] == tuple(given['terminal_word']) == (2,1,1,2,1,1)
    assert ready(current[-6:])
    completion = rim_colours(current[-6:])
    assert completion is not None
    target_field = dict(zip(interior,current))
    for p,(_,v) in enumerate(ports):
        target_field[edge(v,ring[layout[1][p]])] = current[len(interior)+p]
    for k in range(8):
        target_field[edge(ring[k],ring[(k+1)%8])] = completion[k]
    target_field[edge(ring[1],ring[5])] = completion[8]
    assert set(target_field) == {edge(v,w) for v,ws in target.items() for w in ws}
    assert all({target_field[edge(v,w)] for w in ws} == {1,2,3} for v,ws in target.items())
    files = [Path(__file__).resolve(),INPUT,source,proof,old_proof,
             LEAN/'L0IsolatedPentagonSourceAudit.lean',
             HERE/'check_branched_constructor_repair.py',
             HERE/'check_l0_hexagon_supplier_obstruction.py',
             HERE/'check_l0_pentagon_trap_extraction.py',HERE/'check_l0_two_phase_selection.py']
    return {
        'classification':'NATIVE_SITE_OUTSIDE_UNCONDITIONAL_MARKED_PAIR_SUPPLY',
        'source_id':given['source_id'], 'native_endpoints':endpoints,
        'source_faces':{'pentagons':12,'hexagons':29},
        'source_adjacent_pentagon_pairs':0, 'ordered_path':path,
        'ordered_ports':[list(p) for p in ports],
        'exterior_vertices':len(kept), 'exterior_edges_including_ports':len(exterior),
        'initial_in_smaller_path':True, 'initial_in_finishing_domain':False,
        'actual_current_component_switches':1, 'literal_larger_rim_coloured':True,
        'kernel_scope':'Source rotation and edge identities, actual face orbits, spherical Euler count, all face sizes, absence of every adjacent-pentagon root, proper source field.',
        'kernel_audit':{'module':'L0IsolatedPentagonSourceAudit',
                        'roots':9,'declarations':7949,
                        'axioms':['propext','Classical.choice','Quot.sound']},
        'finite_source_reading_bytes':550, 'proper_source_field_bytes':117,
        'program_scope':'Native 3-connected spherical 5/6 endpoints, literal ordered L0 replacement, exact current-component switch and compatible target colouring.',
        'rejected_claim':'Every native smaller-path field outside Ready can acquire an adjacent-pentagon source by recolouring or changing its root.',
        'not_refuted':['Supply under hypothetical permanent blocking','Unrestricted L0 classwise repair','A larger-region compositional proof'],
        'new_source_maps':0, 'class_enumeration':False,
        'sha256':{p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in files}}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check',action='store_true')
    args = parser.parse_args()
    result = replay()
    if args.check:
        assert json.loads(RECEIPT.read_text()) == result
        print('Isolated-pentagon source replay passed.')
    else:
        RECEIPT.write_text(json.dumps(result,indent=2)+'\n')
        print(json.dumps(result,indent=2))
