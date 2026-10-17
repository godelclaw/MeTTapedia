"""Replay the aligned marked-pentagon branch on an existing native graph.

One complete source field and two joint phases are retained. Every selected
set is recomputed as a current maximal component; intermediate fields share
their literal edge values. This is one applicability control, not evidence
that every native class supplies a two-face region or this placement.
"""
from pathlib import Path
import argparse
import hashlib
import json

from check_branched_constructor_repair import expanded_layout, insert, ordered_ports
from check_l0_hexagon_supplier_obstruction import edge, faces, native
from check_l0_pentagon_trap_extraction import components, proper, stars_of, switched
from check_l0_two_phase_selection import ready, rim_colours

HERE = Path(__file__).resolve().parent
INPUT = HERE/'l0-marked-pentagon-input.json'
RECEIPT = HERE/'l0-marked-pentagon-replay.json'


def replay():
    given = json.loads(INPUT.read_text())
    source = HERE/given['source_fixture']
    assert hashlib.sha256(source.read_bytes()).hexdigest() == given['source_sha256']
    raw = json.loads(source.read_text())
    old = {int(v): list(ws) for v, ws in raw['smaller_rotation'].items()}
    path = tuple(raw['path']); ports = ordered_ports(old, path)
    assert ports == list(map(tuple, raw['ports']))
    new, _ = insert(old, path, ports, expanded_layout(path, ports))
    assert new == {int(v): list(ws) for v, ws in raw['larger_rotation'].items()}
    geometry = [native(old), native(new)]
    kept = set(old)-set(path)
    exterior = sorted({edge(v,w) for v in kept for w in old[v] if w in kept})
    exterior += [edge(*p) for p in ports]
    incidence = [set(e)&kept for e in exterior]; stars = stars_of(incidence)
    initial = tuple(given['initial_field'])
    assert len(initial) == len(exterior) == 84 and proper(initial, stars)
    values = dict(zip(exterior, initial))
    for i, colour in enumerate((3,2,1)):
        values[edge(path[i],path[i+1])] = colour
    all_edges = sorted(values); source_field = tuple(values[e] for e in all_edges)
    source_incidence = list(map(set, all_edges)); source_stars = stars_of(source_incidence)
    assert proper(source_field, source_stars)
    assert initial[-6:] == (2,3,3,2,1,1)

    rotation = lambda d: (d[0], old[d[0]][(old[d[0]].index(d[1])+1)%3])
    reverse = lambda d: (d[1], d[0])
    following = lambda d: reverse(rotation(d))
    root = tuple(given['root'])
    a = reverse(rotation(root)); b = following(a); c = following(b)
    f = reverse(rotation(reverse(root))); g = following(f); h = following(g)
    x = rotation(rotation(reverse(rotation(rotation(c)))))
    y = reverse(rotation(rotation(x))); z = reverse(rotation(rotation(y)))
    bases = [rotation(rotation(root)),a,b,c,rotation(rotation(reverse(root))),f,g,h,x,y,z]
    vertices = [d[0] for d in bases]
    assert len(set(vertices)) == 11
    assert tuple(vertices[i] for i in (3,8,9,10)) == path

    def dart(v,s):
        d = bases[v]
        for _ in range(s):
            d = rotation(d)
        return d

    walks = faces(old); which = {d:i for i, face in enumerate(walks) for d in face}
    pair_faces = {which[root], which[rotation(root)]}
    assert pair_faces == set(given['expected_marked_faces'])
    assert all(len(walks[i]) == 5 for i in pair_faces)
    assert len(walks[which[dart(5,0)]]) in (5,6)
    root_index = all_edges.index(edge(*ports[0]))
    marked = next(part for part in components(source_field, (1,2), source_incidence, source_stars)
                  if root_index in part)
    actual_cut = set()
    for i,e in enumerate(all_edges):
        u,v = e
        if (which[u,v] in pair_faces) != (which[v,u] in pair_faces):
            actual_cut.add(i)
    assert marked == actual_cut and len(marked) == 8
    perimeter_slots = [(0,2),(1,1),(2,1),(4,0),(4,2),(5,1),(6,1),(0,0)]
    perimeter = [edge(*dart(v,s)) for v,s in perimeter_slots]
    assert {all_edges[i] for i in marked} == set(perimeter)
    assert [values[e] for e in perimeter] == [1,2,1,2,1,2,1,2]
    candidate_ports = [dart(v,s) for v,s in [(7,2),(6,2),(10,1),(10,2),(8,0),(2,2),(1,2)]]
    assert all(w not in vertices for _,w in candidate_ports)
    assert reverse(dart(9,1)) == dart(5,2)

    current = initial; words = [list(initial[-6:])]; selected_count = 0
    for command in given['steps']:
        pair = tuple(command['pair'])
        actual = components(current, pair, incidence, stars)
        selected = [frozenset(part) for part in command['selected_components']]
        assert len(set(selected)) == len(selected) and all(part in actual for part in selected)
        union = set().union(*selected)
        current = switched(current, pair, union)
        assert proper(current, stars)
        words.append(list(current[-6:])); selected_count += len(selected)
    assert ready(current[-6:])
    rim = rim_colours(current[-6:]); assert rim is not None
    owners = [new[v][old[v].index(u)] for u,v in ports]
    cycle = [owners[0],None,owners[1],owners[2],owners[3],None,owners[4],owners[5]]
    extra = set(new)-kept-set(owners)
    assert len(extra) == 2
    cycle[1] = next(v for v in extra if cycle[0] in new[v] and cycle[2] in new[v])
    cycle[5] = next(v for v in extra if v != cycle[1])
    target = dict(zip(exterior, current))
    for i,e in enumerate(exterior[-6:]):
        del target[e]
        target[edge(owners[i], ports[i][1])] = current[-6+i]
    for i in range(8):
        target[edge(cycle[i],cycle[(i+1)%8])] = rim[i]
    target[edge(cycle[1],cycle[5])] = rim[8]
    target_edges = {edge(v,w) for v, ws in new.items() for w in ws}
    assert set(target) == target_edges
    assert all({target[edge(v,w)] for w in ws} == {1,2,3} for v, ws in new.items())
    assert all(target[e] == current[i] for i,e in enumerate(exterior[:-6]))
    return {
        'native_endpoints': geometry,
        'marked_region_face_lengths': [5,5],
        'marked_component_and_region_boundary_identical': True,
        'root_placement': 3,
        'original_path_and_complete_source_field_retained': True,
        'alternating_perimeter_derived_from_actual_marked_edges': True,
        'all_seven_ports_genuinely_exposed': True,
        'joint_phases': len(given['steps']),
        'selected_current_maximal_components': selected_count,
        'port_words': words,
        'literal_larger_colouring_proper': True,
        'new_graphs_generated': 0,
        'colouring_or_history_search_performed': False,
        'one_reused_graph_applicability_control': True,
        'universal_native_class_selection_proved': False,
        'kernel_certification_of_this_literal_fixture_claimed': False,
        'sha256': {p.name:hashlib.sha256(p.read_bytes()).hexdigest()
                   for p in (INPUT,source,Path(__file__).resolve())},
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args(); result = replay()
    if args.check:
        assert json.loads(RECEIPT.read_text()) == result
        print('Marked pentagon native replay passed: exact region, same-source colours, current joint switches and literal larger colouring.')
    else:
        RECEIPT.write_text(json.dumps(result,indent=2)+'\n')
        print(json.dumps(result,indent=2))


if __name__ == '__main__':
    main()
