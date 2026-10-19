"""Replay one actual P2 relocation on the preserved nonmonotone source.

The three switches are rooted current maximal components. No colouring
class, palette or history search is run. The shared field fills the old
rim and the new path; reversing the latter gives a smaller marked region.
The companion Lean module checks the components, shared field, both local
witnesses and proper complete target incidence field. Native rotations,
facial correspondence and marked areas are independent program checks.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re

import networkx as nx

from check_branched_constructor_repair import edge, expanded_layout, insert, old_path_field, class_check
from check_branched_corner_supply import identify
from check_l0_facial_history_obstruction import components
from check_l0_two_phase_selection import ready
from check_p2_internal_six import admission_checks
from check_p2_structural_inputs import occurrence, patterns
from fullerene_patch_replacements import same_rotation

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
LEAN = ROOT / 'lean/mettapedia/Mettapedia/GraphTheory/FourColor'
PROOF = LEAN / 'P2DefectRelocation.lean'
SOURCE_PROOF = LEAN / 'L0SourceParityReturnObstruction.lean'
INPUT = HERE / 'l0-source-parity-return-input.json'
ESCAPE = HERE / 'l0-union-confinement-input.json'
RECEIPT = HERE / 'p2-defect-relocation-measurements.json'
C = (2,3,3,2,1,1)
D = (1,3,3,2,1,2)


def canonical_piece(mirror=False):
    stars = [[7,8,1], [0,2,5], [1,9,3], [2,10,4],
             [3,11,5], [4,6,1], [5,12,7], [6,13,0]]
    if mirror:
        stars = [s[::-1] for s in stars]
    internal = sorted({edge(v, w) for v, ns in enumerate(stars) for w in ns if w < 8})
    dart = {(a, b): 2*i+k for i, (v, w) in enumerate(internal)
            for k, (a, b) in enumerate(((v,w), (w,v)))}
    for v, ns in enumerate(stars):
        for w in ns:
            if w >= 8:
                dart[v,w] = 18+w-8
    rho, owner = [None]*24, [None]*24
    for v, ns in enumerate(stars):
        for i, w in enumerate(ns):
            owner[dart[v,w]] = v
            rho[dart[v,w]] = dart[v,ns[(i+1) % 3]]
    return dict(interior=18, boundary=6, vertex=owner, rho=rho,
                alpha=[i ^ 1 for i in range(18)] + list(range(18,24)))


def reduce_at(G, reading, mirror):
    inside = set(reading['vertices'])
    ports = reading['ordered_ports']
    path = tuple(range(max(G)+1, max(G)+5))
    owners = (0,2,3,3,1,0)
    H = {v:list(ns) for v, ns in G.items() if v not in inside}
    for p, (v,w) in enumerate(ports):
        H[w][H[w].index(v)] = path[owners[p]]
    a,b,c,d = path
    ns = [[ports[0][1],b,ports[5][1]], [a,c,ports[4][1]],
          [b,ports[1][1],d], [c,ports[2][1],ports[3][1]]]
    for v, star in zip(path, ns):
        H[v] = star[::-1] if mirror else star
    class_check(H)
    return H, path, [(path[owners[p]], w) for p, (_,w) in enumerate(ports)]


def marked_area(H, values, path, ports, details=False):
    graph, faces, labels = class_check(H)
    edges = sorted(edge(v,w) for v,w in graph.edges())
    full = tuple(values[e] for e in edges)
    incidence = list(map(set,edges))
    k, = [set(c) for c in components(full,incidence,(1,2)) if edges.index(edge(*ports[0])) in c]
    base, = set((labels[ports[2]], labels[ports[2][::-1]])) & set(
        (labels[ports[3]], labels[ports[3][::-1]]))
    dual = nx.Graph()
    dual.add_nodes_from(range(len(faces)))
    dual.add_edges_from((labels[v,w],labels[w,v]) for i,(v,w) in enumerate(edges) if i not in k)
    sides = list(nx.connected_components(dual))
    assert len(sides) == 2
    a, = [s for s in sides if base not in s]
    return dict(faces=sorted(a),boundary_edges=[edges[i] for i in sorted(k)]) if details else len(a)


def face_projection(H,G,path,small_ports,original_ports):
    _, original_faces, original_labels = class_check(G)
    _, faces, _ = class_check(H)
    small_inside = set(path)
    seams = dict(zip(small_ports,original_ports))
    seams.update({(b,a):(d,c) for (a,b),(c,d) in list(seams.items())})
    result = {}
    for f, walk in enumerate(faces):
        labels = set()
        for a,b in walk:
            if (a,b) in seams:
                labels.add(original_labels[seams[a,b]])
            elif a not in small_inside and b not in small_inside:
                labels.add(original_labels[a,b])
        assert len(labels) == 1
        result[f] = labels.pop()
    assert len(set(result.values())) == len(faces)
    return result



def vector(text, name):
    return re.search(r'\bdef '+name+r'[^\n]*:=\s*!\[([^\n]*)\]', text)[1]


def integers(text):
    return list(map(int,re.findall(r'\d+', text)))


def flux(word):
    value = 0
    for c in word:
        value ^= c
    return value


def replay():
    raw = json.loads(INPUT.read_text())
    G = {int(v):ns for v,ns in raw['larger_rotation'].items()}
    Hs = {int(v):ns for v,ns in raw['smaller_rotation'].items()}
    original, original_faces, original_labels = class_check(G)
    ambient = {f:[original_labels[b,a] for a,b in walk]
               for f,walk in enumerate(original_faces)}
    admission = admission_checks(nx.Graph((v,w) for v,ns in ambient.items() for w in ns))
    assert admission['admitted'] and min(map(len,original_faces)) == 5
    assert occurrence(patterns()[3],ambient) is not None
    layout = expanded_layout(raw['path'],raw['ports'])
    rebuilt, sv = insert(Hs,raw['path'],raw['ports'],layout)
    assert rebuilt == G and layout[1] == [0,2,3,4,6,7]
    s_inside = set(sv)
    s_ports_directed = [(sv[layout[1][p]],w) for p,(_,w) in enumerate(raw['ports'])]
    s_ports = [edge(*p) for p in s_ports_directed]
    source_edges = list(map(tuple,raw['exterior_edges']))
    first = raw['return_history'][0]
    initial = tuple(raw['initial_field'])
    c = tuple(3-v if i in first['chain'] else v for i,v in enumerate(initial))
    assert c[-6:] == D
    source_incidence = [set(e)-set(raw['path']) for e in source_edges]
    old_text, text = SOURCE_PROOF.read_text(), PROOF.read_text()
    assert [set(integers(s)) for s in re.findall(r'\{([^}]*)\}',vector(old_text,'inc'))] == source_incidence
    source_closed_edges = source_edges+[edge(a,b) for a,b in zip(raw['path'],raw['path'][1:])]
    assert [set(integers(s)) for s in re.findall(r'\{([^}]*)\}',vector(old_text,'sourceInc'))] == list(map(set,source_closed_edges))
    assert integers(vector(old_text,'a1')) == [v-1 for v in c]
    whole_old = dict(zip(source_edges,c))
    whole_old.update(old_path_field(raw['path'],raw['ports'],D))
    old_marked = marked_area(Hs,whole_old,raw['path'],list(map(tuple,raw['ports'])),True)
    old_projection = face_projection(Hs,G,raw['path'],list(map(tuple,raw['ports'])),s_ports_directed)
    old_original_faces = {old_projection[f] for f in old_marked['faces']}
    assert len(old_original_faces) == 8

    selected_faces = {8,10}
    assert selected_faces <= old_original_faces
    assert all(len(original_faces[f]) == 5 for f in selected_faces)
    inside = {v for f in selected_faces for v,_ in original_faces[f]}
    assert len(inside) == 8 and not inside&s_inside
    for mirror in (False,True):
        reading = identify(G,inside,canonical_piece(mirror))
        if reading:
            break
    assert reading
    Ht,path,t_ports_small = reduce_at(G,reading,mirror)
    assert len(Hs) == len(Ht) == 58 and len(G) == 62
    roundtrip,new_vertices = insert(Ht,path,t_ports_small,expanded_layout(path,t_ports_small))
    relabel = dict(zip(new_vertices,reading['vertices']))
    relabel.update({v:v for v in set(G)-inside})
    assert same_rotation(G,{relabel[v]:[relabel[w] for w in ns]
                            for v,ns in roundtrip.items()})
    t_ports = [edge(*p) for p in reading['ordered_ports']]
    t_values = {edge(v,w):whole_old[edge(v,w)] for v in inside for w in G[v]}
    assert tuple(t_values[e] for e in t_ports) == (3,1,1,3,3,3)
    ear = {edge(v,w) for v,w in old_marked['boundary_edges'] if v in inside and w in inside}
    assert len(ear) == 7
    arc = nx.Graph(list(ear))
    assert set(arc) == inside and nx.is_tree(arc)
    assert sorted(d for _,d in arc.degree()) == [1,1,2,2,2,2,2,2]
    assert {e for e in t_values if set(e)<=inside}-ear == {
        edge(reading['vertices'][1],reading['vertices'][5]),
        edge(reading['vertices'][2],reading['vertices'][3])}
    assert all(t_values[e] == 3 for e in t_values if set(e)<=inside and e not in ear)

    escaping = json.loads(ESCAPE.read_text())['exchange_component']
    assert set(escaping) in [set(p) for p in components(c,source_incidence,(2,3))]
    assert all(e<78 for e in escaping)
    chord = edge(reading['vertices'][1],reading['vertices'][5])
    assert source_edges.index(chord) in escaping

    outside = set(G)-inside-s_inside
    common = sorted({edge(v,w) for v,ns in G.items() for w in ns
                     if not ({v,w}<=inside or {v,w}<=s_inside)})
    assert len(outside) == 46 and len(common) == 75
    assert nx.is_connected(original.subgraph(outside))
    common_incidence = [set(e)&outside for e in common]
    initial_values = dict(zip(source_edges,c))
    initial_values.update(dict(zip(s_ports,D)))
    current = tuple(initial_values[e] for e in common)
    old_ports = [common.index(e) for e in s_ports]
    new_ports = [common.index(e) for e in t_ports]
    source_lookup = {e:i for i,e in enumerate(source_edges)}
    old_lookup = {e:78+p for p,e in enumerate(s_ports)}
    old_map = [old_lookup[e] if e in old_lookup else source_lookup[e] for e in common]
    assert len(set(old_map)) == 75
    assert integers(vector(text,'commonOldEdge')) == old_map
    assert integers(vector(text,'newPort')) == [old_map[e] for e in new_ports]
    assert integers(vector(text,'targetPort')) == new_ports
    assert sorted(inside) == integers(re.search(r'def cutVertices[^\n]*:=([^\n]*)',text)[1])
    expected_set = set(integers(re.search(r'def commonEdges[^\n]*:=([^\n]*)',text)[1]))
    assert set(old_map) == expected_set

    def proper(field):
        assert all({field[i] for i,e in enumerate(common_incidence) if v in e} == {1,2,3}
                   for v in outside)
    proper(current)
    fluxes = [[flux(current[i] for i in old_ports),flux(current[i] for i in new_ports)]]
    history = []
    for k,(pair,root) in enumerate((((1,2),0),((2,3),2),((1,3),1))):
        chosen, = [p for p in components(current,common_incidence,pair) if old_ports[root] in p]
        contacts = [i for i,e in enumerate(old_ports) if e in chosen]
        target_contacts = [i for i,e in enumerate(new_ports) if e in chosen]
        assert len(contacts) == len(target_contacts) == 1
        route = integers(re.search(r'\bdef route'+str(k)+r'[^\n]*:=\s*\[([^]]*)\]',text)[1])
        assert route == [old_map[e] for e in chosen]
        current = tuple(sum(pair)-v if i in chosen else v for i,v in enumerate(current))
        proper(current)
        fluxes.append([flux(current[i] for i in old_ports),flux(current[i] for i in new_ports)])
        history.append(dict(pair=pair,old_contact=contacts,new_contact=target_contacts,
                            current_component_edges=len(chosen)))
    assert fluxes == [[0,0],[3,3],[2,2],[0,0]]
    ws = tuple(current[i] for i in old_ports)
    wt = tuple(current[i] for i in new_ports)
    assert ws == (2,1,2,2,1,2) and wt == (1,2,1,2,3,3) and not ready(wt)
    rim_witness = (3,2,3,1,3,2,3,1,1)
    extras = re.findall(r'!\[([^]]*)\]',text.split('def targetValue',1)[1].split('private theorem targetNeighbours_iff',1)[0])
    assert integers(extras[0]) == [c-1 for c in rim_witness]
    source_cores = dict(zip(common,current))
    for i in range(8):
        source_cores[edge(sv[i],sv[(i+1)%8])] = rim_witness[i]
    source_cores[edge(sv[1],sv[5])] = rim_witness[8]
    path_values = old_path_field(path,t_ports_small,wt)
    assert path_values is not None
    assert integers(extras[1]) == [path_values[edge(a,b)]-1 for a,b in zip(path,path[1:])]
    replacement = {edge(*p):edge(*q) for p,q in zip(reading['ordered_ports'],t_ports_small)}
    physical = {replacement.get(e,e):value for e,value in source_cores.items()}
    physical.update(path_values)
    target_edges = [replacement.get(e,e) for e in common]
    target_edges += [edge(sv[i],sv[(i+1)%8]) for i in range(8)]
    target_edges += [edge(sv[1],sv[5])]+[edge(a,b) for a,b in zip(path,path[1:])]
    assert len(set(target_edges)) == 87
    assert set(physical) == set(target_edges) == {edge(v,w) for v,ns in Ht.items() for w in ns}
    assert all({physical[edge(v,w)] for w in ns} == {1,2,3} for v,ns in Ht.items())
    vertices = sorted(Ht)
    vertex_index = {v:i for i,v in enumerate(vertices)}
    target_inc = [{vertex_index[v] for v in e} for e in target_edges]
    literal_inc = [set(integers(s)) for s in re.findall(r'\{([^}]*)\}',vector(text,'targetInc'))]
    assert target_inc == literal_inc
    expected_retained = [vertex_index[v] if v in outside else 0 for v in range(58)]
    assert integers(vector(text,'retainedVertex')) == expected_retained
    assert integers(vector(text,'rimVertex')) == [vertex_index[v] for v in sv]
    assert integers(vector(text,'pathVertex')) == [vertex_index[v] for v in path]
    assert all(physical[target_edges[i]] == current[i] for i in range(75))

    view_ports = t_ports_small[3:]+t_ports_small[:3]
    view_path = path[::-1]
    palette = {1:2,2:1,3:3}
    final = {e:palette[v] for e,v in physical.items()}
    target_word = tuple(final[edge(*p)] for p in view_ports)
    assert target_word == D
    assert all({final[edge(v,w)] for w in ns} == {1,2,3} for v,ns in Ht.items())
    target_region = marked_area(Ht,final,view_path,view_ports,True)
    target_projection = face_projection(Ht,G,path,t_ports_small,reading['ordered_ports'])
    assert set(target_projection.values()) == set(range(len(original_faces)))-selected_faces
    source_deleted_faces = {f for f,walk in enumerate(original_faces)
                            if {v for v,_ in walk} <= s_inside}
    assert len(source_deleted_faces) == 2
    assert set(old_projection.values()) == set(range(len(original_faces)))-source_deleted_faces
    target_original_faces = {target_projection[f] for f in target_region['faces']}
    assert len(target_original_faces) == 6 < 8
    assert not target_original_faces <= old_original_faces
    files = [Path(__file__),INPUT,ESCAPE,PROOF,SOURCE_PROOF,LEAN/'P2DefectRelocationAudit.lean']
    files += [HERE/name for name in ('check_branched_constructor_repair.py',
        'check_branched_corner_supply.py','check_stopped_residual_corridor.py',
        'check_stopped_six_port_geometry.py','check_l0_facial_history_obstruction.py',
        'check_l0_two_phase_selection.py','check_p2_internal_six.py','check_p2_structural_inputs.py',
        'configuration_map_isomorphism.py','fullerene_patch_replacements.py')]
    return dict(classification='Kernel-checked physical transport and literal incidence reassembly; native embedding and rank independently program-checked.',
        original_vertices=62, smaller_vertices=58, target_vertices=58,
        common_vertices=46, common_edges=75, contacts=12,
        common_exterior_connected=True, inverse_cyclic_surgery_checked=True,
        face_projection_bijections_checked=True,
        kernel_source_readback_and_target_reassembly=True,
        original_internal_six=admission, retained_index_3_present=True,
        retained62_absence=False, whole_class_minimum=False,
        globally_minimum_P2_witness=False, trapped_class=False,
        source_rank=8, target_rank=6, actual_target_proper=True,
        geometric_site_faces=sorted(selected_faces),
        geometric_site_vertices=sorted(inside),
        ear_seven_edges_on_same_marked_cycle=True,
        escaping_component_contains_new_shared_pentagon_edge=True,
        history=history, hole_fluxes=fluxes,
        old_final_word=ws,new_final_word=wt,
        canonical_target_word=target_word,
        target_port_shift=3, global_palette=palette,
        source_original_faces=sorted(old_original_faces),
        target_original_faces=sorted(target_original_faces),
        target_region_contained_in_source=False,
        independently_supplied_uniform_area_decrease=False,
        universal_site_or_route_supply=False,
        new_graph_inputs=0,new_literal_exterior_colour_fields=0,
        colouring_class_or_history_search=False,
        P2_proved=False,P2_refuted=False,
        unconditional_original_certificate_dependencies_removed=0,
        source_sha256={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in files})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check',action='store_true')
    args = parser.parse_args()
    result = json.loads(json.dumps(replay()))
    if args.check:
        assert result == json.loads(RECEIPT.read_text()), 'Defect relocation receipt differs.'
    else:
        RECEIPT.write_text(json.dumps(result,indent=2)+'\n')
    print('P2 defect relocation: PASS; three actual switches, complete compatible target, canonical marked area8->6; no universal P2 claim.')


if __name__ == '__main__':
    main()
