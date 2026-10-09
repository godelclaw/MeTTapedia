#!/usr/bin/env python3
"""Replay literal branched fullerene constructions and complete repair spaces.

The geometry is B_(i,j) from Brinkmann, Goedgebeur and McKay,
arXiv:1207.7010v2, Figures 1 and 2, building on Hasheminezhad, Fleischner
and McKay (2008). This test uses B_(0,0) in five overlapping constructions.
Every permitted smaller-map colouring is checked, modulo the six global
colour permutations. Histories use actual exterior components, including
closed components, and reconstruct genuine colourings of each new map.

These are independent finite program checks. No Lean family theorem,
unbounded occurrence supply or catalogue reduction is claimed.
"""
from __future__ import annotations

import argparse
from collections import Counter, deque
from functools import lru_cache
from itertools import permutations, combinations
import hashlib
import json
from pathlib import Path

import networkx as nx
from check_stopped_residual_corridor import class_check

C = {1, 2, 3}
HERE = Path(__file__).resolve().parent


def edge(v, w):
    return tuple(sorted((v, w)))

C20_ROTATION = ((1, 10, 19), (0, 2, 8), (1, 3, 6), (2, 19, 4), (3, 17, 5), (4, 15, 6), (5, 7, 2), (6, 14, 8), (7, 9, 1), (8, 13, 10), (9, 11, 0), (10, 12, 18), (11, 13, 16), (12, 9, 14), (13, 7, 15), (14, 5, 16), (15, 17, 12), (16, 4, 18), (17, 19, 11), (18, 3, 0))


def ordered_ports(rotation, path):
    inside = set(path)
    boundary = [(v, w) for v in path for w in rotation[v] if w not in inside]
    if len(boundary) != len(path)+2:
        return None
    def ret(d):
        for _ in range(2*len(path)+4):
            v, w = d
            d = v, rotation[v][(rotation[v].index(w)+1) % 3]
            if d[1] not in inside:
                return d
            d = d[::-1]
        return None
    for start in boundary:
        order = [start]
        for _ in range(len(boundary)-1):
            order.append(ret(order[-1]))
        if None not in order and len(set(order)) == len(boundary) and ret(order[-1]) == start:
            # Start immediately after the two boundary incidences of endpoint zero.
            if order[0][0] == path[0] and order[-1][0] == path[0] and order[1][0] != path[0]:
                return order
    return None


def expanded_layout(path, ports):
    owners = [path.index(v) for v, w in ports]
    positions = [0]
    holes = {}
    for a, b in zip(owners, owners[1:]):
        start = positions[-1]
        for k in range(1, abs(a-b)):
            old_vertex = a+k*(1 if b > a else -1)
            holes[old_vertex] = start+k
        positions.append(start+max(1, abs(a-b)))
    size = positions[-1]+1
    assert size == 2*len(path)
    assert set(holes) == set(range(1, len(path)-1))
    chords = {holes[j]: holes[j+1] for j in range(1, len(path)-1, 2)}
    chords |= {b:a for a,b in list(chords.items())}
    assert set(positions).isdisjoint(chords)
    assert set(positions) | set(chords) == set(range(size))
    return size, positions, chords


def occurrences(rotation, protected, i, j):
    _, faces, labels = class_check(rotation)
    size = 2*(i+j)+6
    result, seen = [], set()
    for u in rotation:
        for v in rotation[u]:
            for sign in (1, 2):
                path = [u,v]
                for k in range(size-2):
                    previous, current = path[-2:]
                    turn = sign if k % 2 == 0 else 3-sign
                    if k >= 2*i+2:
                        turn = 3-turn
                    path.append(rotation[current][(rotation[current].index(previous)+turn) % 3])
                if len(set(path)) != size or set(path) & protected:
                    continue
                key = min(tuple(path), tuple(reversed(path)))
                if key in seen:
                    continue
                ports = ordered_ports(rotation, path)
                if ports is None:
                    continue
                sector = [labels[p] for p in ports]
                if len(set(sector)) != len(sector):
                    continue
                # A face label reads the sector immediately preceding this port.
                # The endpoint pentagon is between its two consecutive ports.
                tip = max(k for k, (v,w) in enumerate(ports) if v == path[-1])
                if len(faces[sector[0]]) != 5 or len(faces[sector[tip]]) != 5:
                    continue
                layout = expanded_layout(path, ports)
                seen.add(key)
                result.append((tuple(path), ports, layout))
    return result


@lru_cache(maxsize=8192)
def extension(word, positions_tuple, chords_tuple, size):
    port = dict(zip(positions_tuple, word))
    chords = dict(chords_tuple)
    def visit(v, previous, start, cycle, rung):
        if v == size:
            return (cycle, rung) if previous == start else None
        options = [port[v]] if v in port else ([rung[chords[v]]] if chords[v] < v else sorted(C-{previous}))
        for extra in options:
            if previous == extra:
                continue
            following = (C-{previous,extra}).pop()
            updated = rung if v in port or chords[v] < v else rung | {v:extra}
            found = visit(v+1, following, start, cycle+[following], updated)
            if found is not None:
                return found
        return None
    for start in sorted(C):
        found = visit(0,start,start,[],{})
        if found is not None:
            return found
    return None


def insert(rotation, path, ports, layout):
    size, positions, chords = layout
    vertices = tuple(range(max(rotation)+1,max(rotation)+1+size))
    for direction in (0,1):
        new = {v:list(ws) for v,ws in rotation.items() if v not in path}
        for k,(v,w) in enumerate(ports):
            new[w][new[w].index(v)] = vertices[positions[k]]
        for k,v in enumerate(vertices):
            previous, following = vertices[(k-1) % size], vertices[(k+1) % size]
            if k in chords:
                extra = vertices[chords[k]]
                new[v] = [previous,extra,following] if direction == 0 else [previous,following,extra]
            else:
                extra = ports[positions.index(k)][1]
                new[v] = [previous,following,extra] if direction == 0 else [previous,extra,following]
        try:
            _, faces, _ = class_check(new)
        except AssertionError:
            continue
        before = Counter(map(len,class_check(rotation)[1]))
        expected = before.copy()
        expected[6] += len(path)//2
        assert Counter(map(len,faces)) == expected, (path, [path.index(v) for v,w in ports], layout, before, Counter(map(len,faces)), direction)
        return new,vertices
    raise AssertionError('No spherical ordered replacement.')


def data(rotation,path,ports):
    retained=set(rotation)-set(path)
    edges=sorted({edge(v,w) for v in retained for w in rotation[v] if w in retained})
    index={e:k for k,e in enumerate(edges)}
    incidence={v:[index[edge(v,w)] for w in rotation[v] if w in retained] for v in retained}
    for k,(_,v) in enumerate(ports):incidence[v].append(len(edges)+k)
    assert all(len(xs)==3 and len(set(xs))==3 for xs in incidence.values())
    root=min(incidence);fixed=incidence[root]
    return retained,edges,incidence,fixed


def enumerate_fields(incidence,fixed,size):
    states=set();triples=list(incidence.values());initial=[0]*size
    for k,c in zip(fixed,(1,2,3)):initial[k]=c
    def visit(state):
        while True:
            changed=False
            for triple in triples:
                assigned=[state[k] for k in triple if state[k]]
                if len(set(assigned))!=len(assigned):return
                if len(assigned)==2:
                    for k in triple:
                        if not state[k]:state[k]=(C-set(assigned)).pop();changed=True
            if not changed:break
        remaining=[xs for xs in triples if any(state[k]==0 for k in xs)]
        if not remaining:
            states.add(tuple(state))
            return
        triple=max(remaining,key=lambda xs:sum(bool(state[k]) for k in xs))
        fresh=[k for k in triple if not state[k]];available=C-{state[k] for k in triple if state[k]}
        for colours in permutations(available):
            update=state.copy()
            for k,c in zip(fresh,colours):update[k]=c
            visit(update)
    visit(initial)
    return states


def proper(rotation, field):
    return all({field[edge(v, w)] for w in rotation[v]} == C for v in rotation)


def old_path_field(path, ports, word):
    at = {v: [] for v in path}
    for (v, _), colour in zip(ports, word):
        at[v].append(colour)
    if len(set(at[path[0]])) != 2 or len(set(at[path[-1]])) != 2:
        return None
    previous = at[path[0]][0] ^ at[path[0]][1]
    result = {edge(path[0], path[1]): previous}
    for k, v in enumerate(path[1:-1], 1):
        assert len(at[v]) == 1
        following = previous ^ at[v][0]
        if {previous, following, at[v][0]} != C:
            return None
        result[edge(v, path[k+1])] = following
        previous = following
    return result if {previous, *at[path[-1]]} == C else None


def moves(state, retained, edges, ports, fixed):
    roots = [v for _, v in ports]
    for pair in combinations((1, 2, 3), 2):
        active = nx.Graph()
        active.add_nodes_from(retained)
        active.add_edges_from(e for e, c in zip(edges, state) if c in pair)
        for selected in nx.connected_components(active):
            updated = list(state)
            for k, e in enumerate(edges):
                if set(e) <= selected and updated[k] in pair:
                    updated[k] = sum(pair)-updated[k]
            for k, v in enumerate(roots):
                if v in selected and updated[len(edges)+k] in pair:
                    updated[len(edges)+k] = sum(pair)-updated[len(edges)+k]
            rename = {updated[k]: c for k, c in zip(fixed, (1, 2, 3))}
            assert len(rename) == 3
            normalized = tuple(rename[c] for c in updated)
            if normalized != state:
                yield normalized, pair, tuple(sorted(selected)), rename


def outside_field(edges, ports, state):
    result = dict(zip(edges, state))
    for k, (v, w) in enumerate(ports):
        result[edge(v, w)] = state[len(edges)+k]
    return result


def repair_and_reconstruct(rotation, new, vertices, path, ports, layout,
                           retained, edges, fixed, state, distances, palette):
    size, positions, chords = layout
    actual = tuple(palette[c] for c in state)
    source = outside_field(edges, ports, actual)
    old = old_path_field(path, ports, actual[-len(ports):])
    assert old is not None
    source.update(old)
    assert proper(rotation, source)
    history = []
    while distances[state]:
        candidate = next(m for m in moves(state, retained, edges, ports, fixed)
                         if distances.get(m[0]) == distances[state]-1)
        following, pair, selected, rename = candidate
        physical_pair = tuple(palette[c] for c in pair)
        active = nx.Graph()
        active.add_nodes_from(retained)
        active.add_edges_from(e for e, c in zip(edges, actual) if c in physical_pair)
        assert set(selected) in list(nx.connected_components(active))
        changed = list(actual)
        for k, e in enumerate(edges):
            if set(e) <= set(selected) and changed[k] in physical_pair:
                changed[k] = sum(physical_pair)-changed[k]
        touched = []
        for k, (_, v) in enumerate(ports):
            if v in selected and changed[len(edges)+k] in physical_pair:
                changed[len(edges)+k] = sum(physical_pair)-changed[len(edges)+k]
                touched.append(k)
        palette = {rename[c]: palette[c] for c in C}
        actual = tuple(changed)
        assert actual == tuple(palette[c] for c in following)
        field = outside_field(edges, ports, actual)
        assert all({field[edge(v, w)] for w in rotation[v]} == C for v in retained)
        history.append({'pair': physical_pair, 'component_vertices': selected,
                        'ordered_ports_changed': touched})
        state = following
    witness = extension(actual[-len(ports):], tuple(positions),
                        tuple(sorted(chords.items())), size)
    assert witness is not None
    cycle, rungs = witness
    target = dict(zip(edges, actual))
    for k, (_, w) in enumerate(ports):
        target[edge(vertices[positions[k]], w)] = actual[len(edges)+k]
    for k, v in enumerate(vertices):
        target[edge(v, vertices[(k+1) % size])] = cycle[k]
    for k, colour in rungs.items():
        target[edge(vertices[k], vertices[chords[k]])] = colour
    assert proper(new, target)
    return source, target, history


def rotation_hash(rotation):
    rows = [(v, rotation[v]) for v in sorted(rotation)]
    return hashlib.sha256(json.dumps(rows, separators=(',', ':')).encode()).hexdigest()


def audit_case(rotation, path, ports, layout):
    retained, edges, incidence, fixed = data(rotation, path, ports)
    states = enumerate_fields(incidence, fixed, len(edges)+len(ports))
    size, positions, chords = layout
    good = {s for s in states if extension(s[-len(ports):], tuple(positions),
                                          tuple(sorted(chords.items())), size) is not None}
    permitted = {s for s in states if old_path_field(path, ports, s[-len(ports):]) is not None}
    distances = {s: 0 for s in good}
    queue = deque(sorted(good))
    while queue:
        state = queue.popleft()
        for following, _, _, _ in moves(state, retained, edges, ports, fixed):
            assert following in states
            if following not in distances:
                distances[following] = distances[state]+1
                queue.append(following)
    assert permitted <= distances.keys(), 'Actual smaller colouring has no repair in its complete exterior component orbit.'
    new, vertices = insert(rotation, path, ports, layout)
    assert set(map(len, class_check(new)[1])) <= {5, 6}
    for state in sorted(permitted):
        for colours in permutations((1, 2, 3)):
            repair_and_reconstruct(rotation, new, vertices, path, ports, layout,
                                   retained, edges, fixed, state, distances,
                                   dict(zip((1, 2, 3), colours)))
    record = {
        'source_vertices': len(rotation), 'target_vertices': len(new),
        'inverse_vertices_removed': len(new)-len(rotation),
        'source_face_counts': dict(Counter(map(len, class_check(rotation)[1]))),
        'target_face_counts': dict(Counter(map(len, class_check(new)[1]))),
        'source_rotation_sha256': rotation_hash(rotation),
        'target_rotation_sha256': rotation_hash(new),
        'old_path': path, 'ordered_ports': ports,
        'new_cycle_vertices': vertices, 'port_positions': positions,
        'chord_pairs': sorted((a, z) for a, z in chords.items() if a < z),
        'palette_normalized_exterior_fields': len(states),
        'permitted_smaller_fields_modulo_palette': len(permitted),
        'verified_smaller_fields_including_all_six_palettes': 6*len(permitted),
        'repairable_exterior_fields_modulo_palette': len(distances),
        'minimum_component_switch_counts': dict(Counter(distances[s] for s in permitted)),
        'maximum_component_switches': max(distances[s] for s in permitted),
        'all_actual_components_included': True,
        'every_reconstructed_field_proper': True,
    }
    return record, new, vertices, (retained, edges, fixed, permitted, distances)


def replay():
    rotation = {v: list(ws) for v, ws in enumerate(C20_ROTATION)}
    assert dict(Counter(map(len, class_check(rotation)[1]))) == {5: 12}
    latest = set()
    actual_field = None
    initial_field = None
    records = []
    for step in range(5):
        sites = occurrences(rotation, set(), 0, 0)
        meeting = [s for s in sites if set(s[0]) & latest] if latest else sites
        assert meeting, 'The next overlapping B00 occurrence is not supplied in this replay.'
        path, ports, layout = meeting[0]
        record, new, vertices, inputs = audit_case(rotation, path, ports, layout)
        retained, edges, fixed, permitted, distances = inputs
        if actual_field is None:
            state = min(permitted)
            palette = {c: c for c in C}
        else:
            current = tuple(actual_field[e] for e in edges)+tuple(actual_field[edge(*p)] for p in ports)
            rename = {current[k]: c for k, c in zip(fixed, (1, 2, 3))}
            state = tuple(rename[c] for c in current)
            palette = {rename[c]: c for c in C}
            assert state in permitted
        source, rebuilt, history = repair_and_reconstruct(rotation, new, vertices, path, ports, layout,
                                                          retained, edges, fixed, state, distances, palette)
        if actual_field is not None:
            assert source == actual_field
        else:
            initial_field = sorted((e, c) for e, c in source.items())
        record.update({'step': step, 'available_occurrences': len(sites),
                       'occurrences_meeting_previous_patch': len(meeting),
                       'shared_witness_history': history})
        records.append(record)
        rotation, actual_field, latest = new, rebuilt, set(vertices)
    assert proper(rotation, actual_field)
    return {
        'scope': 'Independent complete finite colouring-space checks on five actual overlapping B00 constructions; no unbounded family theorem or Lean reducibility certificate.',
        'source': 'Brinkmann, Goedgebeur and McKay, arXiv:1207.7010v2, Figures 1 and 2; Hasheminezhad, Fleischner and McKay (2008).',
        'native_c20_field': initial_field,
        'cases': records,
        'total_palette_normalized_permitted_smaller_fields': sum(r['permitted_smaller_fields_modulo_palette'] for r in records),
        'total_verified_smaller_fields_with_all_six_palettes': sum(r['verified_smaller_fields_including_all_six_palettes'] for r in records),
        'same_actual_intermediate_maps_and_colourings': True,
        'catalogue_entries_removed': 0,
        'original_certificate_dependencies_removed': 0,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    result = replay()
    receipt = HERE/'branched-constructor-repair-replay.json'
    if args.check:
        recorded = json.loads(receipt.read_text())
        assert json.loads(json.dumps(result)) == recorded, 'Replay differs from the recorded evidence.'
        count = result['total_verified_smaller_fields_with_all_six_palettes']
        print(f'Five overlapping B00 constructions; all {count} smaller fields and shared actual witnesses checked.')
    else:
        print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
