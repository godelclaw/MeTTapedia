"""Replay a native Ready-free return with opposite source circuit parities.

This reads one literal field and seven component lists. It recomputes
maximal components at every step and checks both source completions and a
separate rim repair. It performs no colouring or history search.
"""
from pathlib import Path
from itertools import chain
import argparse
import hashlib
import json
import re

from check_branched_constructor_repair import (
    edge, expanded_layout, insert, old_path_field, ordered_ports,
)
from check_l0_facial_history_obstruction import components, facewalk, rim
from check_l0_path_preservation import native
from check_l0_two_phase_selection import ready

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
LEAN = ROOT/'lean/mettapedia/Mettapedia/GraphTheory/FourColor'
INPUT = HERE/'l0-source-parity-return-input.json'
RECEIPT = HERE/'l0-source-parity-return-replay.json'


def replay():
    data = json.loads(INPUT.read_text())
    old = {int(v): vs for v, vs in data['smaller_rotation'].items()}
    path = tuple(data['path'])
    assert len(set(path)) == 4
    assert {edge(v, w) for v in path for w in old[v] if w in path} == {
        edge(v, w) for v, w in zip(path, path[1:])}
    ports = ordered_ports(old, path)
    assert ports == list(map(tuple, data['ports']))
    assert [path.index(v) for v, _ in ports] == [0, 2, 3, 3, 1, 0]
    layout = expanded_layout(path, ports)
    new, vertices = insert(old, path, ports, layout)
    assert new == {int(v): vs for v, vs in data['larger_rotation'].items()}
    geometry = [native(old), native(new)]
    faces = facewalk(old)
    which = {d: i for i, f in enumerate(faces) for d in f}
    sectors = [which[p] for p in ports]
    assert len(set(sectors)) == 6
    assert all(len(faces[sectors[p]]) == 5 for p in (0, 3))

    kept = set(old)-set(path)
    physical = sorted({edge(v, w) for v in kept for w in old[v] if w in kept})
    physical += [edge(*p) for p in ports]
    assert physical == list(map(tuple, data['exterior_edges']))
    incidence = [set(e) & kept for e in physical]
    stars = {v: {i for i, e in enumerate(incidence) if v in e} for v in kept}
    assert all(len(s) == 3 for s in stars.values())

    def proper(c):
        return all({c[e] for e in s} == {1, 2, 3} for s in stars.values())

    def switched(c, command):
        pair = tuple(command['pair'])
        chosen = command['chain']
        assert set(chosen) in [set(c) for c in components(c, incidence, pair)]
        assert len(chosen) == len(set(chosen))
        assert all(set(incidence[e]) & set(incidence[f]) for e, f in zip(chosen, chosen[1:]))
        d = tuple(sum(pair)-a if e in chosen else a for e, a in enumerate(c))
        assert proper(d)
        return d

    initial = tuple(data['initial_field'])
    assert len(initial) == 84 and proper(initial) and not ready(initial[-6:])
    current = initial
    fields = [initial]
    for command in data['return_history']:
        current = switched(current, command)
        assert not ready(current[-6:])
        fields.append(current)
    assert len(fields) == 8

    # Full source incidence retains each literal seam edge, including its
    # deleted path endpoint. Both complete fields use this same incidence.
    source_edges = physical + [edge(path[i], path[i+1]) for i in range(3)]
    assert len(set(source_edges)) == 87
    assert set(source_edges) == {edge(v, w) for v, vs in old.items() for w in vs}
    counts = []
    for s, c in enumerate((initial, current)):
        internal = old_path_field(path, ports, c[-6:])
        assert internal is not None
        assert [internal[source_edges[84+i]] for i in range(3)] == data['endpoint_path_colours'][s]
        sewn = dict(zip(physical, c)) | internal
        assert all({sewn[edge(v, w)] for w in ws} == {1, 2, 3} for v, ws in old.items())
        colouring = tuple(sewn[e] for e in source_edges)
        partitions = []
        for p, pair in enumerate(((1, 2), (1, 3), (2, 3))):
            actual = components(colouring, list(map(set, source_edges)), pair)
            given = data['endpoint_source_components'][s][p]
            assert {frozenset(a) for a in actual} == {frozenset(a) for a in given}
            assert len(list(chain.from_iterable(given))) == len(set(chain.from_iterable(given)))
            partitions.append(len(actual))
        counts.append(partitions)
    assert counts == [[2, 1, 3], [3, 2, 2]]

    # A different history from the SAME initial field succeeds. Returning
    # without Ready is not a permanently trapped class or an L0 refutation.
    current = initial
    for command in data['repair_history']:
        current = switched(current, command)
    x = data['literal_rim']
    assert rim(current[-6:]) is not None and len(x) == 9
    completed = dict(zip(physical[:78], current[:78]))
    for p, (_, v) in enumerate(ports):
        completed[edge(vertices[layout[1][p]], v)] = current[78+p]
    for i in range(8):
        completed[edge(vertices[i], vertices[(i+1) % 8])] = x[i]
    completed[edge(vertices[1], vertices[5])] = x[8]
    assert set(completed) == {edge(v, w) for v, ws in new.items() for w in ws}
    assert all({completed[edge(v, w)] for w in ws} == {1, 2, 3} for v, ws in new.items())

    proof = LEAN/'L0SourceParityReturnObstruction.lean'
    text = proof.read_text()
    def definition(name):
        return re.search(r'^def '+name+r'[^\n]*', text, re.MULTILINE).group()
    def lists(name):
        return [list(map(int, x.split(','))) for x in re.findall(r'(?<!!)\[([0-9, ]+)\]', definition(name))]
    encoded = re.search(r'!\[([0-9, ]+)\]', definition('initialAssignment')).group(1)
    assert list(map(int, encoded.split(','))) == [a-1 for a in initial]
    for i, c in enumerate(fields[1:], 1):
        encoded = re.search(r'!\[([0-9, ]+)\]', definition('a'+str(i))).group(1)
        assert list(map(int, encoded.split(','))) == [a-1 for a in c]
    assert lists('chains') == [c['chain'] for c in data['return_history']]
    assert [list(map(int, x)) for x in re.findall(r'\(([0-9]+),([0-9]+)\)', definition('pairs'))] == [
        [a-1 for a in c['pair']] for c in data['return_history']]
    assert [set(map(int, x.split(','))) for x in re.findall(r'\{([0-9, ]+)\}', definition('inc'))] == incidence
    assert [set(map(int, x.split(','))) for x in re.findall(r'\{([0-9, ]+)\}', definition('sourceInc'))] == list(map(set, source_edges))
    for s, given in enumerate(data['endpoint_source_components']):
        block = re.search(r'^def sourceChains'+str(s)+r'\b.*?(?=^def )',
                          text, re.MULTILINE | re.DOTALL).group()
        encoded = [list(map(int, x.split(',')))
                   for x in re.findall(r'(?<!!)\[([0-9, ]+)\]', block)]
        assert encoded == list(chain.from_iterable(given))
    assert lists('repairChains') == [c['chain'] for c in data['repair_history']]
    assert [list(map(int, x)) for x in re.findall(r'\(([0-9]+),([0-9]+)\)', definition('repairPairs'))] == [
        [a-1 for a in c['pair']] for c in data['repair_history']]
    c = initial
    for i, command in enumerate(data['repair_history'], 1):
        c = switched(c, command)
        encoded = re.search(r'!\[([0-9, ]+)\]', definition('repairAssignment'+str(i))).group(1)
        assert list(map(int, encoded.split(','))) == [a-1 for a in c]
    sources = [Path(__file__), INPUT, proof,
               ROOT/'lean/mettapedia/Mettapedia/GraphTheory/Kempe/ChainCount.lean']
    return {
        'kind': 'solver-free literal geometry and component-history replay',
        'native_endpoints': geometry,
        'ordered_six_distinct_sectors': True,
        'exterior_vertices': len(kept), 'exterior_edges': len(physical),
        'initial_fields': 1, 'actual_current_component_return_switches': 7,
        'all_eight_recorded_fields_avoid_Ready': True,
        'both_endpoint_fields_admit_smaller_path': True,
        'source_pair_circuit_counts': counts,
        'source_curve_totals': list(map(sum, counts)),
        'same_literal_source_incidence': True,
        'separate_literal_rim_repair_switches': len(data['repair_history']),
        'target_colouring_checked_at_every_vertex': True,
        'history_or_colouring_search_used': False,
        'native_geometry_kernel_certified': False,
        'unrestricted_L0_or_permanently_trapped_class_refuted': False,
        'source_hashes': {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in sources},
    }


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    result = replay()
    if args.check:
        assert json.loads(RECEIPT.read_text()) == result, 'Replay differs from saved evidence.'
    else:
        RECEIPT.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(result, indent=2))
