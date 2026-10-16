"""Replay a contained face exchange and a missed intermediate finishing choice.

The uniform containment and strict-decrease theorem is proved separately in
NestedKempeRegionExchange.lean. This solver-free program checks two literal
native occurrences. It proves neither supply of a nested exchange nor a
permanently blocked class.
"""
from collections import defaultdict
from pathlib import Path
import argparse
import hashlib
import json

import check_l0_pentagon_trap_extraction as physical

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PROOF = ROOT/'lean/mettapedia/Mettapedia/GraphTheory/FourColor/NestedKempeRegionExchange.lean'
INPUT = HERE/'l0-conjugate-exchange-input.json'
RECEIPT = HERE/'l0-nested-exchange-replay.json'
native = physical.source_check


def model(raw):
    rotation = {int(v): tuple(ws) for v, ws in raw['smaller_rotation'].items()}
    path = tuple(raw['path'])
    assert len(set(path)) == 4
    assert {native.edge(v, w) for v in path for w in rotation[v] if w in path} == {
        native.edge(v, w) for v, w in zip(path, path[1:])}
    ports = native.construction.ordered_ports(rotation, path)
    assert ports == list(map(tuple, raw['ports']))
    assert [path.index(v) for v, _ in ports] == [0, 2, 3, 3, 1, 0]
    target, _ = native.construction.insert(rotation, path, ports,
                                         native.construction.expanded_layout(path, ports))
    geometry = [native.native(rotation), native.native(target)]
    faces = native.faces(rotation)
    incident = defaultdict(set)
    for f, walk in enumerate(faces):
        for d in walk:
            incident[native.edge(*d)].add(f)
    assert all(len(fs) == 2 for fs in incident.values())
    # Every sector of the actual occurrence is a distinct source face.
    # The two endpoint sectors are pentagons before the expansion.
    sector = [{f for f, face in enumerate(faces) if p in face} for p in ports]
    assert all(len(s) == 1 for s in sector)
    sector = [next(iter(s)) for s in sector]
    assert len(set(sector)) == 6 and all(len(faces[sector[p]]) == 5 for p in (0, 3))
    kept = set(rotation)-set(path)
    edges = sorted({native.edge(v, w) for v in kept for w in rotation[v] if w in kept})
    physical_edges = edges+[native.edge(*p) for p in ports]
    incidence = [set(e) for e in edges]+[{w} for _, w in ports]
    stars = physical.stars_of(incidence)
    return rotation, path, ports, physical_edges, incidence, stars, faces, incident, geometry


def conjugate():
    raw = json.loads(INPUT.read_text())
    rotation, path, ports, edges, incidence, stars, _, _, geometry = model(raw)
    base = len(edges)-6
    c = tuple(raw['initial_field'])
    assert len(c) == len(edges) and physical.proper(c, stars)
    assert raw['initial_starts'] == [[0, 3], [1, 2], [0, 2]]
    assert raw['initial_ends'] == [[5, 4], [5, 4], [1, 3]]
    assert raw['marked_starts'] == [[0, 3], [0, 1], [1, 2]]
    assert raw['marked_ends'] == [[5, 4], [4, 2], [5, 3]]
    assert [op['pair'] for op in raw['operations']] == [
        [1, 2], [2, 3], [1, 2], [2, 3], [1, 3]]
    assert raw['operations'][0]['root'] == raw['operations'][2]['root'] == base
    assert raw['operations'][1]['root'] == raw['operations'][3]['root'] == raw['shared_root']

    def component(field, pair, root):
        assert field[root] in pair
        return next(s for s in physical.components(field, pair, incidence, stars) if root in s)

    def step(field, command):
        pair = tuple(command['pair'])
        chain = command['chain']
        assert len(chain) == len(set(chain))
        assert all(incidence[a] & incidence[b] for a, b in zip(chain, chain[1:]))
        selected = component(field, pair, command['root'])
        assert selected == frozenset(chain)
        result = physical.switched(field, pair, selected)
        assert physical.proper(result, stars)
        return result

    marked = step(c, raw['operations'][0])
    for field, chains, starts, ends in (
            (c, raw['initial_chains'], raw['initial_starts'], raw['initial_ends']),
            (marked, raw['marked_chains'], raw['marked_starts'], raw['marked_ends'])):
        for j, pair in enumerate(physical.PAIRS):
            for h in range(2):
                chain = chains[j][h]
                assert len(chain) == len(set(chain))
                assert all(incidence[a] & incidence[b] for a, b in zip(chain, chain[1:]))
                actual = component(field, pair, base+starts[j][h])
                assert actual == frozenset(chain)
                assert {e-base for e in actual if e >= base} == {starts[j][h], ends[j][h]}
        full = dict(zip(edges, field))
        full.update(native.construction.old_path_field(path, ports, field[-6:]))
        assert all({full[native.edge(v, w)] for w in ws} == {1, 2, 3}
                   for v, ws in rotation.items())
    assert c[-6:] == (2, 3, 3, 2, 1, 1)
    assert marked[-6:] == (1, 3, 3, 2, 1, 2)
    prepared = step(c, raw['operations'][1])
    middle = step(prepared, raw['operations'][2])
    returned = step(middle, raw['operations'][3])
    finished = step(prepared, raw['operations'][4])
    shared = raw['shared_root']
    assert shared in component(c, (1, 2), base)
    assert shared in component(c, (2, 3), shared)
    assert all(e < base for e in raw['operations'][1]['chain'])
    assert prepared[-6:] == c[-6:] and prepared[shared] == middle[shared] == 3
    assert returned[shared] == c[shared]
    assert all(not native.ready(f[-6:]) for f in (c, prepared, middle, returned))
    assert native.rim_colours(finished[-6:]) == raw['rim_colours']
    def finishing_choices(field):
        return sum(native.ready(physical.switched(field, pair, comp)[-6:])
                   for pair in physical.PAIRS
                   for comp in physical.components(field, pair, incidence, stars))
    assert finishing_choices(prepared) == 2 and finishing_choices(returned) == 0
    return {
        'native_endpoints': geometry,
        'full_matching_packets_before_and_after_marked_switch': True,
        'actual_conjugate_component_sizes': [len(op['chain']) for op in raw['operations'][1:4]],
        'conjugate_prefixes_reaching_Ready': 0,
        'finishing_history_component_sizes': [len(raw['operations'][i]['chain']) for i in (1, 4)],
        'immediate_finishing_choices_after_preparation_and_return': [2, 0],
        'literal_terminal_rim': True,
        'source_shared_field_retained': True,
        'whole_class_minimality_supplied': False,
        'geometric_or_incidence_witness_kernel_certified': False,
    }


def nested():
    raw = json.loads((HERE/'l0-neutral-minimum-input.json').read_text())
    rotation, path, ports, edges, incidence, stars, faces, incident, geometry = model(raw)
    field = tuple(json.loads((HERE/'l0-two-phase-selection-input.json').read_text())[
        'two_phase_obstruction_input'])
    assert physical.proper(field, stars)
    full = dict(zip(edges, field))
    full.update(native.construction.old_path_field(path, ports, field[-6:]))
    source_edges = sorted(full)
    index = {e: i for i, e in enumerate(source_edges)}
    source_incidence = list(map(set, source_edges))
    source_stars = physical.stars_of(source_incidence)
    C = tuple(full[e] for e in source_edges)
    assert physical.proper(C, source_stars)
    root = index[edges[-3]]

    def component(current, pair):
        return next(s for s in physical.components(current, pair, source_incidence,
                                                   source_stars) if root in s)

    def region(cycle, face):
        adjacency = [set() for _ in faces]
        for e, fs in incident.items():
            if index[e] not in cycle:
                a, b = fs
                adjacency[a].add(b)
                adjacency[b].add(a)
        seen, queue = {face}, [face]
        for a in queue:
            for b in adjacency[a]-seen:
                seen.add(b)
                queue.append(b)
        assert {index[e] for e, fs in incident.items() if len(fs & seen) == 1} == set(cycle)
        return seen

    X = component(C, (1, 2))
    rows = []
    for f, face in enumerate(faces):
        Y = frozenset(index[native.edge(*d)] for d in face)
        if len(face) != 6 or {C[e] for e in Y} != {1, 3}:
            continue
        if not {e for e in Y if C[e] == 1} <= X:
            continue
        assert root not in Y and all(source_edges[e] in edges[:-6] for e in Y)
        assert Y in physical.components(C, (1, 3), source_incidence, source_stars)
        D = physical.switched(C, (1, 3), Y)
        assert physical.proper(D, source_stars)
        A = region(X, f)
        reference = min(set(range(len(faces)))-A)
        after = component(D, (1, 2))
        B = set(range(len(faces)))-region(after, reference)
        assert B < A
        rows.append({'old_faces': len(A), 'new_faces': len(B),
                     'old_marked_edges': len(X), 'new_marked_edges': len(after),
                     'exchange_faces': 1, 'root_retained': True})
    assert rows
    return {'native_endpoints': geometry, 'actual_nested_exchanges': rows,
            'universal_nesting_supply_proved': False, 'witness_kernel_certified': False}


def replay():
    return {
        'scope': 'Two exact native occurrences, no solver, graph census or orbit search.',
        'conjugate': conjugate(), 'nested': nested(),
        'uniform_kernel_theorem': 'NestedKempeRegionExchange.nested_exchange_decreases',
        'uniform_theorem_assumes_actual_nesting_and_connected_old_exterior': True,
        'universal_L0_selection_proved': False, 'permanent_native_trap_proved': False,
        'sha256': {'input': hashlib.sha256(INPUT.read_bytes()).hexdigest(),
                   'replay': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                   'uniform_proof': hashlib.sha256(PROOF.read_bytes()).hexdigest()},
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    result = replay()
    if args.check:
        assert result == json.loads(RECEIPT.read_text())
        print('Native nested 11-to-6 face descent and the missed intermediate finishing choice passed.')
    else:
        RECEIPT.write_text(json.dumps(result, indent=2)+'\n')
        print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
