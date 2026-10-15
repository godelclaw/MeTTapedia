"""Replay the same native obstruction at an absolute geometric minimum.

The source path is reversed, without changing the complete shore field.
Distances and alternating-colour parity give an independent lower bound
on every proper fixed-boundary field. The next actual return bounds two
faces and gives a seven-edge source cut, not a forbidden smaller cut.
"""
from collections import deque
from pathlib import Path
import argparse
import hashlib
import json

import check_l0_hexagon_supplier_obstruction as source_check

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
PROOF = REPO/'lean/mettapedia/Mettapedia/GraphTheory/FourColor/L0MinimumSupplierObstruction.lean'


def replay():
    previous = source_check.replay()
    given_path = HERE/'l0-hexagon-supplier-input.json'
    given = json.loads(given_path.read_text())
    source = HERE/given['source_fixture']
    original = json.loads(source.read_text())
    rotation = {int(v): list(ws) for v, ws in original['smaller_rotation'].items()}
    old_path = tuple(given['path'])
    old_ports = list(map(tuple, given['ports']))
    path = old_path[::-1]
    ports = source_check.construction.ordered_ports(rotation, path)
    assert ports == old_ports[3:]+old_ports[:3]
    kept = set(rotation)-set(path)
    labels = {v: i for i, v in enumerate(sorted(kept))}
    edges = sorted({source_check.edge(v, w) for v in kept for w in rotation[v] if w in kept})
    field = tuple(given['initial_field'])
    all_edges = edges+[source_check.edge(*p) for p in old_ports]
    incidence = [set(e) & kept for e in all_edges]
    stars = {v: {e for e, vs in enumerate(incidence) if v in vs} for v in kept}

    def component(current, pair, root):
        found, queue = {root}, [root]
        assert current[root] in pair
        for e in queue:
            for v in incidence[e]:
                for f in stars[v]-found:
                    if current[f] in pair:
                        found.add(f)
                        queue.append(f)
        return found

    def proper(current):
        return all({current[e] for e in s} == {1, 2, 3} for s in stars.values())

    assert proper(field)
    word = field[-3:]+field[-6:-3]
    assert word == (2, 3, 1, 3, 2, 1)
    marked = component(field, (1, 3), 51)
    marked_vertices = set().union(*(incidence[e] for e in marked))
    assert len(marked) == 6 and len(marked_vertices) == 5
    assert {labels[v] for v in marked_vertices} == {6, 7, 8, 19, 20}
    assert sorted((e-51+3) % 6 for e in marked if e >= 51) == [3, 5]

    root = ports[3][1]
    distances, queue = {root: 0}, deque([root])
    while queue:
        v = queue.popleft()
        for w in rotation[v]:
            if w in kept and w not in distances:
                distances[w] = distances[v]+1
                queue.append(w)
    bounds = []
    for p, (_, v) in enumerate(ports):
        if p == 3 or word[p] not in (1, 3):
            continue
        same = word[p] == word[3]
        bound = distances[v]
        # A primal path with n edges has n+2 physical edges, including
        # both ports. Alternation gives equal endpoint colours iff n is odd.
        if (bound % 2 == 1) != same:
            bound += 1
        bounds.append({'port': p, 'source_vertex': v, 'distance': distances[v],
                       'same_endpoint_colour': same, 'parity_adjusted_lower_bound': bound})
    assert min(b['parity_adjusted_lower_bound'] for b in bounds) == 4

    old_target, old_new_vertices = source_check.construction.insert(
        rotation, old_path, old_ports, source_check.construction.expanded_layout(old_path, old_ports))
    new_target, new_vertices = source_check.construction.insert(
        rotation, path, ports, source_check.construction.expanded_layout(path, ports))
    correspondence = {v: v for v in kept}
    correspondence.update({v: old_new_vertices[(i+4) % 8] for i, v in enumerate(new_vertices)})
    for v, ws in new_target.items():
        observed = [correspondence[w] for w in ws]
        expected = old_target[correspondence[v]]
        assert any(observed == expected[k:]+expected[:k] for k in range(3))
    geometry = [source_check.native(rotation), source_check.native(new_target)]

    following = tuple(4-c if e in marked else c for e, c in enumerate(field))
    assert proper(following)
    following_word = following[-3:]+following[-6:-3]
    assert following_word == (2, 3, 1, 1, 2, 3)
    assert source_check.construction.old_path_field(path, ports, following_word) is None
    returned = component(following, (1, 2), 51)
    ends = sorted((e-51+3) % 6 for e in returned if e >= 51)
    assert ends == [2, 3]
    cycle_edges = {all_edges[e] for e in returned}
    cycle_vertices = set().union(*(set(e) for e in cycle_edges))
    assert len(cycle_edges) == len(cycle_vertices) == 9
    assert all(sum(v in e for e in cycle_edges) == 2 for v in cycle_vertices)
    walks = source_check.faces(rotation)
    face_of = {d: i for i, f in enumerate(walks) for d in f}
    dual = {i: set() for i in range(len(walks))}
    for v, ws in rotation.items():
        for w in ws:
            if source_check.edge(v, w) not in cycle_edges:
                dual[face_of[v, w]].add(face_of[w, v])
    face_region = {face_of[ports[3]]}
    queue = list(face_region)
    for f in queue:
        for g in dual[f]-face_region:
            face_region.add(g)
            queue.append(g)
    boundary = {source_check.edge(v, w) for f in face_region for v, w in walks[f]
                if face_of[w, v] not in face_region}
    assert boundary == cycle_edges
    assert sorted(len(walks[f]) for f in face_region) == [5, 6]
    region = {v for f in face_region for v, _ in walks[f]}
    cut = {source_check.edge(v, w) for v in region for w in rotation[v] if w not in region}
    assert len(cut) == 7
    inside = {v: [w for w in rotation[v] if w in region] for v in region}
    outside = {v: [w for w in rotation[v] if w not in region] for v in rotation if v not in region}
    assert source_check.connected(inside, ()) and source_check.connected(outside, ())
    ranks = [sum(map(len, g.values()))//2-len(g)+1 for g in [inside, outside]]
    assert ranks == [2, 13]
    paths = [Path(__file__).resolve(), Path(source_check.__file__), given_path, source, PROOF]
    return {'native_endpoints': geometry, 'reversed_source_path': list(path),
            'port_half_turn': [3, 4, 5, 0, 1, 2],
            'same_source_and_isomorphic_oriented_target': True,
            'literal_reversed_locked_word': list(word),
            'marked_pair': [1, 3], 'marked_original_port': 0, 'marked_reversed_port': 3,
            'marked_retained_vertex_indices': sorted(labels[v] for v in marked_vertices),
            'marked_physical_edges': len(marked), 'marked_retained_vertices': len(marked_vertices),
            'all_proper_fixed_boundary_fields_lower_bound': 5,
            'lower_bound_argument': 'Other active terminals have primal distance at least four after alternating-colour parity; a port component is a path.',
            'independent_terminal_bounds': bounds,
            'geometric_global_minimum_attained': True,
            'no_initial_closed_component': previous['initial_closed_components'] == 0,
            'arbitrary_two_phase_obstruction_transported': True,
            'next_return': {'ports': ends, 'physical_edges': len(returned),
                            'source_cycle_edges': [list(e) for e in sorted(cycle_edges)],
                            'enclosed_face_lengths': [5, 6], 'actual_source_cut': [list(e) for e in sorted(cut)],
                            'cut_size': len(cut), 'both_sides_connected': True,
                            'both_sides_cycle_ranks': ranks,
                            'contradicts_cyclic_five_connectivity': False},
            'three_switch_repair_transports': True,
            'permanently_blocked_class_refuted': False, 'unrestricted_L0_refuted': False,
            'source_graphs_added': 0, 'exterior_colouring_classes_enumerated': False,
            'sha256': {str(p.relative_to(REPO)): hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    result = replay()
    if args.check:
        saved = json.loads((HERE/'l0-minimum-supplier-measurements.json').read_text())
        assert saved['program_result'] == result
        print('Geometric-minimum replay passed: identical native source, reversed cyclic ports, absolute five-vertex bound, nine-edge return and actual seven-edge cyclic cut.')
    else:
        print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
