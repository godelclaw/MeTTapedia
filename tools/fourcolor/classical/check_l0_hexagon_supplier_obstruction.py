"""Replay a native obstruction to an initial absorbed-hexagon supplier.

The saved field has no closed current component, misses Ready after every
two-pair-phase schedule, and has a literal three-component rim repair.
This refutes the stated short-phase supplier, not persistent blocking or
the unrestricted L0 contract. No exterior class enumeration is used.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
import argparse
import hashlib
import json
import re

import check_branched_constructor_repair as construction
from check_l0_two_phase_selection import ready, rim_colours

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
LEAN = REPO/'lean/mettapedia/Mettapedia/GraphTheory/FourColor'
INPUT = HERE/'l0-hexagon-supplier-input.json'
PROOF = LEAN/'L0HexagonSupplierObstruction.lean'
PAIRS = ((1, 2), (1, 3), (2, 3))


def edge(a, b):
    return tuple(sorted((a, b)))


def connected(rotation, deleted):
    remaining = set(rotation)-set(deleted)
    if not remaining:
        return True
    found = {min(remaining)}
    queue = list(found)
    for v in queue:
        for w in rotation[v]:
            if w in remaining and w not in found:
                found.add(w)
                queue.append(w)
    return found == remaining


def faces(rotation):
    unseen = {(v, w) for v, ws in rotation.items() for w in ws}
    result = []
    while unseen:
        dart = min(unseen)
        start, face = dart, []
        while dart in unseen:
            unseen.remove(dart)
            face.append(dart)
            a, b = dart
            dart = b, rotation[b][(rotation[b].index(a)+1) % 3]
        assert dart == start
        result.append(face)
    return result


def native(rotation):
    assert all(len(ws) == len(set(ws)) == 3 and v not in ws
               and all(v in rotation[w] for w in ws)
               for v, ws in rotation.items())
    for count in range(3):
        for deleted in combinations(rotation, count):
            assert connected(rotation, deleted)
    walks = faces(rotation)
    assert len(rotation)-3*len(rotation)//2+len(walks) == 2
    lengths = Counter(map(len, walks))
    assert lengths[5] == 12 and set(lengths) <= {5, 6}
    assert all(len({v for v, _ in f}) == len(f) for f in walks)
    return {'vertices': len(rotation), 'pentagons': lengths[5],
            'hexagons': lengths[6], 'three_vertex_connected': True,
            'spherical_rotation': True}


def replay():
    given = json.loads(INPUT.read_text())
    source = HERE/given['source_fixture']
    assert hashlib.sha256(source.read_bytes()).hexdigest() == given['source_sha256']
    raw = json.loads(source.read_text())
    old = {int(v): tuple(ws) for v, ws in raw['smaller_rotation'].items()}
    path = tuple(given['path'])
    ports = list(map(tuple, given['ports']))
    assert len(path) == len(set(path)) == 4
    assert {edge(v, w) for v in path for w in old[v] if w in path} == {
        edge(v, w) for v, w in zip(path, path[1:])}
    assert set(ports) == {(v, w) for v in path for w in old[v] if w not in path}
    assert [path.index(v) for v, _ in ports] == [0, 2, 3, 3, 1, 0]
    for i, dart in enumerate(ports):
        for _ in range(12):
            v, w = dart
            dart = v, old[v][(old[v].index(w)+1) % 3]
            if dart[1] not in path:
                break
            dart = dart[::-1]
        assert dart == ports[(i+1) % 6]
    old_faces = faces(old)
    labels = {d: i for i, f in enumerate(old_faces) for d in f}
    sectors = [labels[p] for p in ports]
    assert len(set(sectors)) == 6
    assert len(old_faces[sectors[0]]) == len(old_faces[sectors[3]]) == 5
    new, _ = construction.insert(old, path, ports, construction.expanded_layout(path, ports))
    geometry = [native(old), native(new)]

    retained = set(old)-set(path)
    assert connected(old, path)
    vertices = {v: i for i, v in enumerate(sorted(retained))}
    edges = sorted({edge(v, w) for v in retained for w in old[v] if w in retained})
    all_edges = edges+[edge(*p) for p in ports]
    incidence = [{vertices[v] for v in e if v in retained} for e in all_edges]
    stars = [{e for e, vs in enumerate(incidence) if v in vs} for v in range(len(retained))]
    assert all(len(s) == 3 for s in stars)
    proof = PROOF.read_text()
    encoded = re.search(r'^def inc[^\n]+', proof, re.MULTILINE).group()
    assert [set(map(int, s.split(','))) for s in re.findall(r'\{([0-9, ]+)\}', encoded)] == incidence
    row = re.search(r'^def initialAssignment[^\n]+!\[([0-9, ]+)\]', proof, re.MULTILINE)
    initial = tuple(given['initial_field'])
    assert tuple(1+int(c) for c in row[1].split(',')) == initial
    assert len(initial) == len(incidence) == 57 and initial[-6:] == (3, 2, 1, 2, 3, 1)

    def proper(field):
        return all({field[e] for e in star} == {1, 2, 3} for star in stars)

    def components(field, pair):
        unused = {e for e, c in enumerate(field) if c in pair}
        result = []
        while unused:
            region = {min(unused)}
            queue = list(region)
            for e in queue:
                for v in incidence[e]:
                    for f in stars[v] & unused-region:
                        if field[f] in pair:
                            region.add(f)
                            queue.append(f)
            unused -= region
            result.append(frozenset(region))
        return result

    def switch(field, pair, selected):
        after = tuple(sum(pair)-c if e in selected else c for e, c in enumerate(field))
        assert proper(after)
        assert set(components(after, pair)) == set(components(field, pair))
        return after

    def phases(field):
        for pair in PAIRS:
            regions = components(field, pair)
            for mask in range(1 << len(regions)):
                selected = frozenset().union(*(r for i, r in enumerate(regions) if mask >> i & 1))
                yield switch(field, pair, selected)

    assert proper(initial)
    full = dict(zip(all_edges, initial))
    full.update(construction.old_path_field(path, ports, initial[-6:]))
    assert set(full) == {edge(v, w) for v, ws in old.items() for w in ws}
    assert all({full[edge(v, w)] for w in old[v]} == {1, 2, 3} for v in old)
    initial_components = []
    for pair in PAIRS:
        for region in components(initial, pair):
            ends = sorted(e-len(edges) for e in region if e >= len(edges))
            assert ends
            initial_components.append({'pair': list(pair), 'edges': len(region), 'port_ends': ends})
    marked = next(r for r in initial_components if r['pair'] == [1, 2] and 3 in r['port_ends'])
    assert marked['port_ends'] == [2, 3]
    first = list(phases(initial))
    total = 0
    for middle in first:
        assert not ready(middle[-6:])
        for last in phases(middle):
            total += 1
            assert not ready(last[-6:])
    assert len(first) == 12 and len(set(first)) == 10 and total == 176

    current, words = initial, [list(initial[-6:])]
    for i, command in enumerate(given['actual_repair'], 1):
        pair = tuple(command['pair'])
        chosen = frozenset(command['component_edge_indices'])
        assert chosen in components(current, pair)
        row = re.search(r'^def after'+str(i)+r'Chain[^\n]+\[([0-9, ]+)\]', proof, re.MULTILINE)
        assert set(map(int, row[1].split(','))) == chosen
        current = switch(current, pair, chosen)
        words.append(list(current[-6:]))
    assert len(words) == 4
    stays_in_smaller = all(construction.old_path_field(path, ports, tuple(w)) is not None for w in words)
    completion = rim_colours(current[-6:])
    assert completion is not None
    owners = [new[v][old[v].index(a)] for a, v in ports]
    core = set(new)-retained
    ring = [owners[0], None, owners[1], owners[2], owners[3], None, owners[4], owners[5]]
    extra = core-set(owners)
    assert len(extra) == 2
    ring[1] = next(v for v in extra if ring[0] in new[v] and ring[2] in new[v])
    ring[5] = next(v for v in extra if v != ring[1])
    expected = {edge(ring[i], ring[(i+1) % 8]) for i in range(8)} | {edge(ring[1], ring[5])}
    assert {edge(v, w) for v in core for w in new[v] if w in core} == expected
    for v in retained:
        for i, w in enumerate(old[v]):
            if w in retained:
                assert new[v][i] == w
    target = dict(zip(edges, current))
    target.update({edge(owners[p], v): current[len(edges)+p] for p, (_, v) in enumerate(ports)})
    target.update({edge(ring[i], ring[(i+1) % 8]): completion[i] for i in range(8)})
    target[edge(ring[1], ring[5])] = completion[8]
    assert set(target) == {edge(v, w) for v, ws in new.items() for w in ws}
    assert all({target[edge(v, w)] for w in new[v]} == {1, 2, 3} for v in new)
    paths = [Path(__file__).resolve(), INPUT, source, PROOF,
             Path(construction.__file__), HERE/'check_l0_two_phase_selection.py']
    return {'native_endpoints': geometry, 'literal_rotation_replacement_checked': True,
            'initial_components': initial_components, 'initial_closed_components': 0,
            'initial_word': list(initial[-6:]), 'marked_port_ends': marked['port_ends'],
            'two_phase_schedules': total, 'distinct_first_phase_fields': len(set(first)),
            'all_two_phase_endpoints_miss_Ready': True,
            'actual_repair_switches': len(words)-1, 'repair_port_words': words,
            'displayed_repair_stays_in_smaller_relation': stays_in_smaller,
            'literal_whole_larger_colouring_checked': True,
            'complete_exterior_colour_space_enumerated': False,
            'permanently_blocked_class_refuted': False, 'unrestricted_L0_refuted': False,
            'sha256': {str(p.relative_to(REPO)): hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    result = replay()
    if args.check:
        saved = json.loads((HERE/'l0-hexagon-supplier-measurements.json').read_text())
        assert saved['program_result'] == result
        print('Hexagon-supplier obstruction replay passed: native 40/44 rotations, no initial closed component, all 176 two-phase schedules, and three literal repair switches.')
    else:
        print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
