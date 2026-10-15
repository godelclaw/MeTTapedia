"""Replay a joint hexagon exchange on the preserved native L0 obstruction.

The universal boundary obstruction and finite strand lemma are Lean proofs.
This independent source replay checks the literal current components, facial
hexagon, complete fields and native endpoint geometry. It does not enumerate
colouring classes or establish universal supply of an exchange.
"""
from itertools import combinations, product
from pathlib import Path
import argparse
import hashlib
import json
import re

import check_l0_facial_history_obstruction as native
from check_l0_two_phase_selection import ready
from check_l0_defect_selector import matchings

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
LEAN = REPO/'lean/mettapedia/Mettapedia/GraphTheory/FourColor'


def components(field, incidence, pair):
    active = {i for i,c in enumerate(field) if c in pair}
    by_vertex = {}
    for e in active:
        for v in incidence[e]: by_vertex.setdefault(v,set()).add(e)
    result = []
    while active:
        region = {min(active)}; queue = list(region)
        for e in queue:
            for v in incidence[e]:
                for f in by_vertex[v]-region:
                    region.add(f); queue.append(f)
        active -= region; result.append(frozenset(region))
    return result


def crossing(a,b,c,d):
    a,b = sorted((a,b)); c,d = sorted((c,d))
    return a<c<b<d or c<a<d<b


def normalization_replay(fields, incidence):
    """Independent finite boundary co-closure and actual-field consumers."""
    def locked(w):
        return w[0]==w[4] and w[1]==w[3] and w[2]==w[5] and len(set(w[:3]))==3
    words={w for w in product((1,2,3),repeat=6)
           if all(w.count(c)%2==0 for c in (1,2,3))}
    accepted={w for w in words if ready(w) or locked(w)}
    ranks={w:0 for w in accepted};rules={};layer_sizes=[len(accepted)]
    while True:
        added={}
        for w in words-accepted:
            for pair in combinations((1,2,3),2):
                possible=matchings(tuple(p for p,c in enumerate(w) if c in pair))
                def flipped(arc):
                    return tuple(sum(pair)-c if p in arc else c for p,c in enumerate(w))
                if all(any(flipped(arc) in accepted for arc in mate) for mate in possible):
                    added[w]=pair;break
        if not added:break
        layer_sizes.append(len(added))
        for w,pair in added.items():ranks[w]=len(layer_sizes)-1;rules[w]=pair
        accepted.update(added)
    assert accepted==words and layer_sizes==[93,24,36,24,6]
    consumers=[]
    for initial in fields:
        current=initial;trace=[]
        while ranks[current[-6:]]:
            pair=rules[current[-6:]];previous=ranks[current[-6:]]
            for component in components(current,incidence,pair):
                following=tuple(sum(pair)-c if e in component else c for e,c in enumerate(current))
                if ranks[following[-6:]]<previous:
                    trace.append([previous,ranks[following[-6:]]]);current=following;break
            else:raise AssertionError('No actual rank-decreasing component')
        assert ready(current[-6:]) or locked(current[-6:])
        consumers.append({'initial_word':list(initial[-6:]),'actual_component_steps':len(trace),
                          'rank_decreases':trace,'terminal_word':list(current[-6:]),
                          'terminal_Ready':ready(current[-6:]),'terminal_Locked':locked(current[-6:])})
    return {'balanced_words':len(words),'layers':layer_sizes,'nonterminal_equality_cases':15,
            'one_locked_equality_pattern':True,'physical_consumers':consumers,
            'locked_repair_proved':False,'new_exterior_colouring_table_bytes':0}


def replay():
    geometry = native.replay()
    source = HERE/'l0-two-phase-selection-input.json'
    given = json.loads(source.read_text())
    fixture = HERE/given['source_fixture']
    assert hashlib.sha256(fixture.read_bytes()).hexdigest() == given['source_sha256']
    case = json.loads(fixture.read_text())
    old = {int(v):ws for v,ws in case['smaller_rotation'].items()}
    new = {int(v):ws for v,ws in case['larger_rotation'].items()}
    retained = sorted(set(old)-set(case['path'])); labels = {v:i for i,v in enumerate(retained)}
    boundary_darts=[(v,a) for a,v in case['ports']]
    first_return=[]
    for root in boundary_darts:
        dart=root;seen=set()
        while True:
            a,b=dart
            if b in labels:a,b=b,a
            dart=(a,old[a][(old[a].index(b)+1)%3])
            if dart in boundary_darts:
                first_return.append(boundary_darts.index(dart));break
            assert dart not in seen
            seen.add(dart)
    assert first_return==[5,0,1,2,3,4]
    reflection=[0,5,4,3,2,1]
    assert [reflection[first_return[reflection[p]]] for p in range(6)]==[1,2,3,4,5,0]
    edges = sorted({native.edge(v,u) for v in retained for u in old[v] if u in labels})
    ports = list(map(tuple,case['ports']))
    incidence = [{labels[v],labels[u]} for v,u in edges]+[{labels[u]} for _,u in ports]
    stars = [{e for e,vs in enumerate(incidence) if v in vs} for v in range(len(retained))]
    proof = LEAN/'L0HexagonExchangeExample.lean'; text = proof.read_text()
    row = re.search(r'^def initialAssignment[^\n]+!\[([0-9, ]+)\]',text,re.MULTILINE)
    current = tuple(1+int(c) for c in row[1].split(','))
    assert list(current) == given['two_phase_obstruction_input']
    assert current[-6:] == (3,2,1,2,3,1)
    assert all({current[e] for e in star} == {1,2,3} for star in stars)
    initial = current

    boundary_plans = 0
    for a,b in combinations((1,2,3),2):
        active = tuple(i for i,c in enumerate(current[-6:]) if c in (a,b))
        for matching in matchings(active):
            for mask in range(1<<len(matching)):
                selected = {p for j,arc in enumerate(matching) if mask>>j&1 for p in arc}
                following = tuple(a^b^c if p in selected else c for p,c in enumerate(current[-6:]))
                assert not ready(following)
                boundary_plans += 1
    assert boundary_plans == 24

    history = []
    for name,pair in [('afterHex',(1,3)),('afterPath',(1,2)),('finished',(1,3))]:
        row = re.search(r'^def '+name+r'Chain[^\n]+\[([0-9, ]+)\]',text,re.MULTILINE)
        selected = frozenset(map(int,row[1].split(',')))
        assert selected in components(current,incidence,pair)
        current = tuple(sum(pair)-c if e in selected else c for e,c in enumerate(current))
        assert all({current[e] for e in star} == {1,2,3} for star in stars)
        history.append((pair,selected,current))
    assert history[0][2][-6:] == initial[-6:]
    assert not ready(history[1][2][-6:]) and ready(current[-6:])
    old_marked=next(c for c in components(initial,incidence,(1,2)) if 54 in c)
    new_marked=next(c for c in components(history[0][2],incidence,(1,2)) if 54 in c)
    old_retained_vertices=set().union(*(incidence[e] for e in old_marked))
    new_retained_vertices=set().union(*(incidence[e] for e in new_marked))
    assert new_retained_vertices<old_retained_vertices
    assert (len(old_retained_vertices),len(new_retained_vertices))==(33,15)
    assert {e-51 for e in old_marked if e>=51}=={3,5}
    assert {e-51 for e in new_marked if e>=51}=={3,5}
    normalization=normalization_replay([initial,history[1][2]],incidence)

    hexagon = history[0][1]
    faces = native.facewalk(old)
    face = next(f for f in faces if {native.edge(*d) for d in f} == {edges[e] for e in hexagon})
    assert len(face) == 6 and len({u for u,_ in face}) == 6
    while initial[edges.index(native.edge(*face[0]))] != 1: face=face[1:]+face[:1]
    order = [u for u,_ in face]
    assert [initial[edges.index(native.edge(*d))] for d in face] == [1,3,1,3,1,3]
    old_path = next(c for c in components(initial,incidence,(1,2)) if 54 in c)
    new_path = next(c for c in components(history[0][2],incidence,(1,2)) if 54 in c)
    assert {e for e in hexagon if initial[e]==1} <= old_path
    assert (len(old_path),len(new_path)) == (34,16)
    assert {e for e in old_path if e>=51} == {e for e in new_path if e>=51} == {54,56}

    # The third outside connector uses the actual removed four-vertex path.
    # It is retained jointly with the two coloured excursions.
    outer_edges = {edges[e] if e<51 else native.edge(*ports[e-51]) for e in old_path-hexagon}
    outer_edges |= {native.edge(a,b) for a,b in zip(case['path'],case['path'][1:])}
    adjacency = {}
    for a,b in outer_edges: adjacency.setdefault(a,set()).add(b);adjacency.setdefault(b,set()).add(a)
    outside_mate = []
    for root in order:
        visited={root}; queue=[root]
        for a in queue:
            for b in adjacency[a]-visited:visited.add(b);queue.append(b)
        ends=set(order)&visited
        assert len(ends)==2 and root in ends
        outside_mate.append(order.index(next(iter(ends-{root}))))
    assert all(not crossing(p,outside_mate[p],q,outside_mate[q]) for p in range(6) for q in range(6))
    assert outside_mate == [5,2,1,4,3,0]

    # Retain every current component when checking the generic graph law.
    # The uncoloured old path may attach additional bulk to a connector.
    core_labels = {v:len(retained)+i for i,v in enumerate(case['path'])}
    ambient_labels = labels | core_labels
    closing = {native.edge(ambient_labels[a],ambient_labels[b])
               for a,b in zip(case['path'],case['path'][1:])}
    physical_edges = [native.edge(*[ambient_labels[v] for v in e]) for e in edges+ports]
    old_active = {physical_edges[e] for e,c in enumerate(initial) if c in (1,2)} | closing
    new_active = {physical_edges[e] for e,c in enumerate(history[0][2]) if c in (1,2)} | closing
    all_outside = old_active-{physical_edges[e] for e in hexagon}
    supplied = LEAN/'L0HexagonComponentSupply.lean'
    supplied_text = supplied.read_text()
    terminal_row = re.search(r'^def port[^\n]+!\[([0-9, ]+)\]',supplied_text,re.MULTILINE)
    terminals = list(map(int,terminal_row[1].split(',')))
    observed = [labels[v] for v in order]
    offset = observed.index(terminals[0]);observed=observed[offset:]+observed[:offset]
    assert observed == terminals or [observed[0]]+observed[:0:-1] == terminals
    before_pair = [1,0,3,2,5,4];after_pair = [5,2,1,4,3,0]
    def added(pair):
        return all_outside | {native.edge(terminals[p],terminals[pair[p]]) for p in range(6)}
    assert added(before_pair)==old_active and added(after_pair)==new_active
    def region(graph,root):
        adjacency={v:set() for v in range(len(old))}
        for a,b in graph:adjacency[a].add(b);adjacency[b].add(a)
        visited={root};queue=[root]
        for v in queue:
            for w in adjacency[v]-visited:visited.add(w);queue.append(w)
        return visited
    old_sizes=[];new_sizes=[]
    for p,root in enumerate(terminals):
        outer=region(all_outside,root)
        assert [q for q,v in enumerate(terminals) if v in outer] == sorted((p,after_pair[p]))
        old_region=region(old_active,root);new_region=region(new_active,root)
        assert new_region==outer and new_region<old_region
        old_sizes.append(len(old_region));new_sizes.append(len(new_region))
    assert old_sizes==[40]*6 and new_sizes==[6,22,22,12,12,6]

    # The old extension supplies a proper colouring of the entire smaller
    # map. Its two-colour graph uses two of the three removed-path edges;
    # the earlier uncoloured geometric closure retained all three.
    word=initial[-6:]
    path_colours=[word[0]^word[5],word[0]^word[5]^word[4],word[2]^word[3]]
    full_initial=dict(zip(physical_edges,initial))
    full_initial.update({native.edge(ambient_labels[a],ambient_labels[b]):c
                         for (a,b),c in zip(zip(case['path'],case['path'][1:]),path_colours)})
    full_after={e:4-c if e in {physical_edges[i] for i in hexagon} else c
                for e,c in full_initial.items()}
    for colouring in [full_initial,full_after]:
        assert all({colouring[native.edge(ambient_labels[v],ambient_labels[u])] for u in ws}=={1,2,3}
                   for v,ws in old.items())
    # Read the same original edge field on all retained source darts,
    # including both halves of internal edges and every exposed half-edge.
    for field in [initial]+[s for _,_,s in history]:
        literal=dict(zip([native.edge(*e) for e in edges+ports],field))
        for v in retained:
            assert {literal[native.edge(v,u)] for u in old[v]}=={1,2,3}
            for u in old[v]:
                if u in labels:
                    assert literal[native.edge(v,u)]==literal[native.edge(u,v)]
        assert [literal[native.edge(*e)] for e in ports]==list(field[-6:])
    full_before_graph={e for e,c in full_initial.items() if c in (1,2)}
    full_after_graph={e for e,c in full_after.items() if c in (1,2)}
    actual_outside=full_before_graph-{physical_edges[e] for e in hexagon}
    endpoint_vertices={v for v in range(40) if sum(v in e for e in actual_outside)==1}
    assert endpoint_vertices==set(terminals)
    assert all(sum(v in e for e in actual_outside) in (1,2) for v in range(40))
    for p,root in enumerate(terminals):
        assert [q for q,v in enumerate(terminals) if v in region(actual_outside,root)]==sorted((p,after_pair[p]))
        assert len(region(full_before_graph,root))==old_sizes[p]
        assert len(region(full_after_graph,root))==new_sizes[p]

    completion = native.rim(current[-6:]); assert completion is not None
    owners = [new[v][old[v].index(a)] for a,v in ports]
    core=set(new)-set(retained)
    vertices=[owners[0],None,owners[1],owners[2],owners[3],None,owners[4],owners[5]]
    extra=core-set(owners)
    vertices[1]=next(v for v in extra if vertices[0] in new[v] and vertices[2] in new[v])
    vertices[5]=next(v for v in extra if v!=vertices[1])
    final=dict(zip(edges,current));final.update({native.edge(owners[p],v):current[51+p] for p,(_,v) in enumerate(ports)})
    final.update({native.edge(vertices[i],vertices[(i+1)%8]):completion[i] for i in range(8)})
    final[native.edge(vertices[1],vertices[5])]=completion[8]
    assert set(final)=={native.edge(v,u) for v,ws in new.items() for u in ws}
    assert all({final[native.edge(v,u)] for u in ws}=={1,2,3} for v,ws in new.items())
    paths=[Path(__file__).resolve(),source,fixture,proof,LEAN/'L0BoundaryMotionObstruction.lean',
           LEAN/'HexagonExcursionExchange.lean',LEAN/'SixPortComponentExchange.lean',
           LEAN/'FacialSixPortPlanarity.lean',LEAN/'DegreeOneBoundaryMatching.lean',
           LEAN/'CubicTwoColourGraph.lean',LEAN/'TwoRegularMatchingCut.lean',
           LEAN/'FacialHexagonColourExchange.lean',LEAN/'FacialHexagonExteriorExchange.lean',
           LEAN/'L0BoundaryNormalizationCases.lean',LEAN/'L0BoundaryNormalization.lean',
           LEAN/'VertexShoreKempeTransport.lean',LEAN/'L0ShoreCompletion.lean',supplied]
    return {'endpoint_vertices':geometry['endpoint_vertices'],'one_phase_boundary_plans':boundary_plans,
            'actual_component_switches':3,'first_component_is_actual_facial_hexagon':True,
            'marked_component_edges_before':34,'marked_component_edges_after':16,
            'joint_outside_connectors':3,'outside_matching':outside_mate,
            'retained_marked_component':{'vertices_before':33,'vertices_after':15,
                'strict_vertex_inclusion_checked':True,'port_endpoints_before_and_after':[3,5]},
            'boundary_normalization':normalization,
            'shore_witness_transport':{'retained_original_edge_values_replayed':True,
                'all_retained_darts_proper_at_each_history_step':True,
                'six_ordered_ports_read_back_exactly':True,
                'native_first_return':first_return,'reflected_cyclic_coordinates':reflection,
                'literal_path_completion_replayed':True},
            'proper_full_source_exchange':{'smaller_path_colours':path_colours,
                'initial_and_after_fields_proper':True,'all_original_vertices_retained':40,
                'exact_degree_one_vertices_are_hexagon_ports':True,
                'other_outside_degrees_two':True,'intrinsic_matching_checked':True,
                'current_two_colour_component_sizes_checked':True},
            'whole_exterior_component_exchange':{
                'all_current_components_retained':True,'old_and_new_graphs_checked':True,
                'outside_matching_independently_checked':True,
                'hexagon_order_reversed':observed!=terminals,
                'old_closed_component_vertices':old_sizes,'new_closed_component_vertices':new_sizes,
                'strict_component_inclusion_checked':True},
            'boundary_words':[list(initial[-6:])]+[list(s[-6:]) for _,_,s in history],
            'literal_larger_colouring_checked':True,'native_census_inputs_added':0,
            'colouring_space_enumerated':False,'universal_exchange_supply_proved':False,
            'unrestricted_L0_refuted':False,
            'sha256':{str(p.relative_to(REPO)):hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}}


def main():
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--check',action='store_true')
    args=parser.parse_args();result=replay()
    if args.check:
        assert json.loads((HERE/'l0-hexagon-exchange-measurements.json').read_text())['program_result']==result
        print('Joint hexagon exchange replay passed: native guards, current component switches, whole-exterior shortening, joint outside connectors and literal larger colouring.')
    else: print(json.dumps(result,indent=2))


if __name__=='__main__':main()
