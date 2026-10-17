"""Replay failure of both rooted orders at an admitted native L0 site.

The source graph is reused. One complete initial field, its marked pair
of pentagons and four actual current-component switches are retained.
Native embedding hypotheses are program checked; the Lean module checks
exactly the corresponding incidence fields and component histories.
"""
from pathlib import Path
from itertools import product
import argparse
import hashlib
import json

from check_branched_constructor_repair import ordered_ports, expanded_layout, insert
from check_l0_hexagon_supplier_obstruction import edge, faces, native
from check_l0_pentagon_trap_extraction import components, proper, stars_of, switched
from check_l0_two_phase_selection import ready

HERE = Path(__file__).resolve().parent
INPUT = HERE/'l0-rooted-exchange-fork-input.json'
RECEIPT = HERE/'l0-rooted-exchange-fork-replay.json'
LEAN = HERE.parents[2]/'lean/mettapedia/Mettapedia/GraphTheory/FourColor/L0RootedExchangeForkObstruction.lean'


def replay():
    given = json.loads(INPUT.read_text())
    source = HERE/given['source_fixture']
    assert hashlib.sha256(source.read_bytes()).hexdigest() == given['source_sha256']
    raw = json.loads(source.read_text())
    old = {int(v): list(ws) for v,ws in raw['smaller_rotation'].items()}
    path = tuple(given['path'])
    ports = ordered_ports(old,path)
    assert ports == list(map(tuple,given['ports']))
    assert [path.index(u) for u,v in ports] == [0,2,3,3,1,0]
    target,_ = insert(old,path,ports,expanded_layout(path,ports))
    admitted = [native(old),native(target)]
    kept = set(old)-set(path)
    exterior = sorted({edge(v,w) for v in kept for w in old[v] if w in kept})
    exterior += [edge(*p) for p in ports]
    incidence = [set(e)&kept for e in exterior]
    stars = stars_of(incidence)
    neighbours = [sorted(set().union(*(stars[v] for v in vs))-{i}) for i,vs in enumerate(incidence)]
    initial = tuple(given['initial_field'])
    assert len(initial) == len(exterior) == 84 and proper(initial,stars)
    assert initial[-6:] == (2,3,3,2,1,1)
    values = dict(zip(exterior,initial))
    for i,c in enumerate((3,2,1)):
        values[edge(path[i],path[i+1])] = c
    source_edges = sorted(values)
    source_field = tuple(values[e] for e in source_edges)
    source_incidence = list(map(set,source_edges))
    source_stars = stars_of(source_incidence)
    assert proper(source_field,source_stars)
    walks = faces(old)
    which = {d:i for i,f in enumerate(walks) for d in f}
    marked_faces = set(given['marked_faces'])
    assert len(marked_faces) == 2 and all(len(walks[i])==5 for i in marked_faces)
    marked = next(part for part in components(source_field,(1,2),source_incidence,source_stars)
                  if source_edges.index(edge(*ports[0])) in part)
    cut = {i for i,(u,v) in enumerate(source_edges)
           if (which[u,v] in marked_faces) != (which[v,u] in marked_faces)}
    assert marked == cut and len(marked)==8
    first = which[ports[0]]
    assert first in marked_faces and which[ports[5][::-1]] == first
    other = next(iter(marked_faces-{first}))
    shared = {edge(*d) for d in walks[first]} & {edge(*d) for d in walks[other]}
    assert len(shared)==1 and values[next(iter(shared))]==3
    start = walks[first].index(ports[0]); pentagon = walks[first][start:]+walks[first][:start]
    shared_index = next(i for i,d in enumerate(pentagon) if edge(*d) in shared)
    root_position = 4-shared_index
    assert root_position == 1
    phase_checks = 0
    boundary_chains = []

    def chain(part,start):
        result = [start]
        while len(result)<len(part):
            choices = [j for j in neighbours[result[-1]] if j in part and j not in result]
            assert len(choices)==1
            result.append(choices[0])
        return result

    for pair in ((1,2),(1,3),(2,3)):
        parts = components(initial,pair,incidence,stars)
        for bits in product((False,True),repeat=len(parts)):
            selected = set().union(*(p for p,b in zip(parts,bits) if b))
            assert not ready(switched(initial,pair,selected)[-6:])
            phase_checks += 1
        boundary = [p for p in parts if any(e>=78 for e in p)]
        boundary.sort(key=lambda p:min(e for e in p if e>=78))
        assert len(boundary)==2
        boundary_chains.append([chain(p,min(e for e in p if e>=78)) for p in boundary])
    records = []; fields = [initial,None,None,None,None]
    chains = []; pairs = []; roots = []
    for row,indices in zip(given['orders'],[(1,3),(2,4)]):
        current = initial; trace = []
        for step,index in zip(row['steps'],indices):
            pair = tuple(step['pair']); root = 78+step['root_port']
            part = set(step['component_chain'])
            assert step['component_chain'][0] == root
            assert part == next(p for p in components(current,pair,incidence,stars) if root in p)
            assert len(part)==len(step['component_chain'])
            assert all(b in neighbours[a] for a,b in zip(step['component_chain'],step['component_chain'][1:]))
            current = switched(current,pair,part)
            assert proper(current,stars) and not ready(current[-6:])
            fields[index] = current
            trace.append({'pair':pair,'root_port':step['root_port'],'word':current[-6:],'component_edges':len(part),'ready':False})
            chains.append(step['component_chain']); pairs.append(tuple(c-1 for c in pair)); roots.append(step['root_port'])
        records.append({'order':row['order'],'steps':trace})
    assert fields[3][-6:] == fields[4][-6:]
    different = sum(a!=b for a,b in zip(fields[3],fields[4]))
    assert different==28

    alternative = given['alternate_repair']
    assert alternative['from']=='after_X' and alternative['pair']==[1,3]
    repair_chain = alternative['component_chain']
    assert repair_chain[0] == 78+alternative['root_port'] == 78
    repair_part = set(repair_chain)
    assert repair_part == next(p for p in components(fields[1],(1,3),incidence,stars) if 78 in p)
    assert len(repair_part)==len(repair_chain)
    assert all(b in neighbours[a] for a,b in zip(repair_chain,repair_chain[1:]))
    repaired = switched(fields[1],(1,3),repair_part)
    assert proper(repaired,stars) and ready(repaired[-6:])
    rim = alternative['rim_colours']
    owners = [target[v][old[v].index(u)] for u,v in ports]
    cycle = [owners[0],None,owners[1],owners[2],owners[3],None,owners[4],owners[5]]
    extra = set(target)-kept-set(owners)
    assert len(extra)==2
    cycle[1] = next(v for v in extra if cycle[0] in target[v] and cycle[2] in target[v])
    cycle[5] = next(v for v in extra if v!=cycle[1])
    result_field = dict(zip(exterior,repaired))
    for i,e in enumerate(exterior[-6:]):
        del result_field[e]
        result_field[edge(owners[i],ports[i][1])] = repaired[-6+i]
    for i in range(8):
        result_field[edge(cycle[i],cycle[(i+1)%8])] = rim[i]
    result_field[edge(cycle[1],cycle[5])] = rim[8]
    assert set(result_field)=={edge(v,w) for v,ws in target.items() for w in ws}
    assert all({result_field[edge(v,w)] for w in ws}=={1,2,3} for v,ws in target.items())
    assert all(result_field[e]==repaired[i] for i,e in enumerate(exterior[:-6]))

    vector = lambda xs: '!['+', '.join(map(str,xs))+']'
    listing = lambda xs: '['+', '.join(map(str,xs))+']'
    finset = lambda xs: '{'+', '.join(map(str,sorted(xs)))+'}'
    expected = [
        'def inc : Edge → Finset Vertex := '+vector(map(finset,incidence)),
        'def neighbours : Edge → List Edge := '+vector(map(listing,neighbours)),
        'def assignments : Fin 5 → Edge → Fin 3 := '+vector(vector(c-1 for c in f) for f in fields),
        'def pairs : Fin 4 → Fin 3 × Fin 3 := '+vector('('+str(a)+','+str(b)+')' for a,b in pairs),
        'def rootPort : Fin 4 → Fin 6 := '+vector(roots),
        'def chains : Fin 4 → List Edge := '+vector(map(listing,chains)),
        'private def boundaryChains : Fin 3 → Fin 2 → List Edge := '+vector(vector(map(listing,row)) for row in boundary_chains),
        'def repairAssignment : Edge → Fin 3 := '+vector(c-1 for c in repaired),
        'def repairChain : List Edge := '+listing(repair_chain),
        'def rimAssignment : Fin 9 → Color := '+vector(['red','blue','purple'][c-1] for c in rim),
    ]
    source_lines = set(LEAN.read_text().splitlines())
    assert all(line in source_lines for line in expected)
    return {
        'native_endpoints':admitted,
        'source_path':path,
        'source_field_proper':True,
        'original_smaller_path_colours':[3,2,1],
        'marked_faces':sorted(marked_faces),
        'marked_face_lengths':[5,5],
        'actual_marked_component_equals_face_boundary':True,
        'root_position':root_position,
        'all_initial_fixed_pair_phase_words_nonfinishing':True,
        'initial_component_union_cases_checked':phase_checks,
        'rooted_orders':records,
        'same_final_six_port_word':True,
        'different_final_exterior_edges':different,
        'literal_lean_fields_and_chain_data_match':True,
        'alternate_repair':{
            'same_complete_intermediate_field':'after_X',
            'pair':[1,3],
            'root_port':0,
            'component_edges':len(repair_part),
            'final_word':repaired[-6:],
            'literal_larger_colouring_proper':True,
            'every_exterior_edge_value_retained':True,
        },
        'native_geometry_kernel_certified':False,
        'permanent_class_avoidance_asserted':False,
        'universal_l0_refuted':False,
        'new_source_graphs':0,
        'new_initial_field_models':1,
        'field_origin':'One targeted countermodel query on a geometrically selected site of the retained graph; no colouring census.',
        'sha256':{p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in (INPUT,source,LEAN,Path(__file__).resolve())},
    }


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check',action='store_true')
    args=parser.parse_args();result=replay()
    # JSON represents tuples as lists.
    result=json.loads(json.dumps(result))
    if args.check:
        assert json.loads(RECEIPT.read_text())==result
        print('Rooted fork replay passed: native endpoints, marked pair, all initial phases, four fork moves, a successful alternative and literal Lean fields.')
    else:
        RECEIPT.write_text(json.dumps(result,indent=2)+'\n')
        print('Saved rooted exchange fork replay.')


if __name__=='__main__':
    main()
