"""Replay two persistent cross-connections at a native pentagon overlap.

All three initial port matchings occur in one proper canonical field.
Both marked connections survive switching the opposite marked component.
The third pair then repairs the rim. This rejects forced change of those
two connections, not unrestricted L0 or a permanently blocked class.

This solver-free replay checks the native rotations and pocket geometry.
The companion Lean module checks the fields, maximal components and repair.
"""
from collections import defaultdict
from pathlib import Path
import argparse
import ast
import hashlib
import json
import re

import check_l0_pentagon_trap_extraction as kempe

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
LEAN = REPO/'lean/mettapedia/Mettapedia/GraphTheory/FourColor'
INPUT = HERE/'l0-two-curve-exchange-input.json'
RECEIPT = HERE/'l0-two-curve-exchange-replay.json'
PROOF = LEAN/'L0TwoCurveExchangeObstruction.lean'
native = kempe.source_check


def literal(text, name):
    row = re.search(r'^def '+name+r'[^\n]*:= (.+)$', text, re.MULTILINE)
    assert row is not None, name
    return ast.literal_eval(row[1].replace('!', ''))


def replay():
    given = json.loads(INPUT.read_text())
    source = HERE/given['source_fixture']
    assert hashlib.sha256(source.read_bytes()).hexdigest() == given['source_sha256']
    raw = json.loads(source.read_text())
    old = {int(v): tuple(ws) for v, ws in raw['smaller_rotation'].items()}
    path = tuple(given['path'])
    assert len(set(path)) == len(path) == 4
    assert {native.edge(v, w) for v in path for w in old[v] if w in path} == {
        native.edge(v, w) for v, w in zip(path, path[1:])}
    ports = native.construction.ordered_ports(old, path)
    assert ports == list(map(tuple, given['ports'])) == list(map(tuple, raw['ports']))
    assert [path.index(v) for v, _ in ports] == [0, 2, 3, 3, 1, 0]
    layout = native.construction.expanded_layout(path, ports)
    new, vertices = native.construction.insert(old, path, ports, layout)
    assert new == {int(v): list(ws) for v, ws in raw['larger_rotation'].items()}
    geometry = [native.native(old), native.native(new)]
    kept = sorted(set(old)-set(path))
    labels = {v: i for i, v in enumerate(kept)}
    edges = sorted({native.edge(v, w) for v in kept for w in old[v] if w in labels})
    physical = edges+[native.edge(*p) for p in ports]
    incidence = [{labels[v] for v in e if v in labels} for e in physical]
    assert len(kept) == 36 and len(edges) == 51 and len(incidence) == 57
    encoded = re.search(r'^def inc[^\n]+', (LEAN/'L0DefectMonotoneTrap.lean').read_text(),
                        re.MULTILINE).group()
    assert [set(map(int, a.split(','))) for a in re.findall(r'\{([0-9, ]+)\}', encoded)] == incidence
    stars = kempe.stars_of(incidence)
    proof = PROOF.read_text()
    field = tuple(given['initial_field'])
    assert tuple(1+c for c in literal(proof, 'initialAssignment')) == field
    assert kempe.proper(field, stars) and field[-6:] == (2, 3, 3, 2, 1, 1)
    assert not native.ready(field[-6:])
    chains = given['initial_chains']
    assert literal(proof, 'initialChains') == chains
    starts = literal(proof, 'starts')
    ends = literal(proof, 'ends')

    def actual(current, pair, port):
        return next(c for c in kempe.components(current, pair, incidence, stars) if 51+port in c)

    def checked_chain(current, pair, port, chain):
        assert len(chain) == len(set(chain))
        assert set(chain) == actual(current, pair, port)
        assert all(incidence[a] & incidence[b] for a, b in zip(chain, chain[1:]))
        return frozenset(chain)

    for j, pair in enumerate(kempe.PAIRS):
        for k, chain in enumerate(chains[j]):
            component = checked_chain(field, pair, starts[j][k], chain)
            assert {e-51 for e in component if e >= 51} == {starts[j][k], ends[j][k]}

    full = dict(zip(physical, field))
    full.update({native.edge(v, w): c for (v, w), c in
                 zip(zip(path, path[1:]), (3, 2, 1))})
    assert set(full) == {native.edge(v, w) for v, ws in old.items() for w in ws}
    assert all({full[native.edge(v, w)] for w in ws} == {1, 2, 3}
               for v, ws in old.items())
    all_edges = sorted(full)
    full_incidence = list(map(set, all_edges))
    full_stars = kempe.stars_of(full_incidence)
    full_field = tuple(full[e] for e in all_edges)
    faces = native.faces(old)
    incident = defaultdict(set)
    for f, walk in enumerate(faces):
        for dart in walk:
            incident[native.edge(*dart)].add(f)

    def pocket(cycle, marked):
        neighbours = [set() for _ in faces]
        for edge, fs in incident.items():
            if edge not in cycle:
                a, b = fs
                neighbours[a].add(b)
                neighbours[b].add(a)
        found, queue = {marked}, [marked]
        for f in queue:
            for g in sorted(neighbours[f]-found):
                found.add(g)
                queue.append(g)
        # Check the exact facial boundary; no auxiliary closed walk is used.
        assert {e for e, fs in incident.items() if len(fs & found) == 1} == cycle
        return found

    regions, marked = [], []
    for j, k, left, right in ((0, 0, 0, 5), (2, 1, 2, 3)):
        candidates = incident[physical[51+left]] & incident[physical[51+right]]
        assert len(candidates) == 1
        pentagon = next(iter(candidates))
        assert len(faces[pentagon]) == 5
        cycle = {physical[e] for e in chains[j][k]}
        full_component = next(c for c in kempe.components(full_field, kempe.PAIRS[j],
                              full_incidence, full_stars)
                              if all_edges.index(physical[51+left]) in c)
        assert {all_edges[e] for e in full_component} == cycle
        assert all(sum(v in e for e in cycle) == 2 for v in set().union(*map(set, cycle)))
        regions.append(pocket(cycle, pentagon))
        marked.append(pentagon)
    assert marked[0] != marked[1]
    assert marked[1] not in regions[0] and marked[0] not in regions[1]
    assert list(map(sorted, regions)) == given['pockets']
    assert regions[0] & regions[1] == {given['overlap_face']}
    overlap = faces[given['overlap_face']]
    assert overlap == list(map(tuple, given['overlap_darts'])) and len(overlap) == 5
    assert all(sum(len(faces[f]) == 5 for f in region) % 2 == 0 for region in regions)

    X, Y = set(chains[0][0]), set(chains[2][1])
    afterX = kempe.switched(field, (1, 2), X)
    afterY = kempe.switched(field, (2, 3), Y)
    assert kempe.proper(afterX, stars) and kempe.proper(afterY, stars)
    for current, pair, port, key, lean_name, expected in (
            (afterX, (2, 3), 2, 'after_X_other_chain', 'afterXOtherChain', {2, 3}),
            (afterY, (1, 2), 0, 'after_Y_other_chain', 'afterYOtherChain', {0, 5})):
        chain = given[key]
        assert literal(proof, lean_name) == chain
        component = checked_chain(current, pair, port, chain)
        assert {e-51 for e in component if e >= 51} == expected

    repair_chain = given['repair_chain']
    assert literal(proof, 'repairChain') == repair_chain
    repaired = checked_chain(afterX, (1, 3), 0, repair_chain)
    terminal = kempe.switched(afterX, (1, 3), repaired)
    assert kempe.proper(terminal, stars)
    rim = given['rim_colours']
    assert native.rim_colours(terminal[-6:]) is not None and len(rim) == 9
    _, positions, chords = layout
    target = dict(zip(edges, terminal))
    target.update({native.edge(vertices[positions[p]], w): terminal[51+p]
                   for p, (_, w) in enumerate(ports)})
    target.update({native.edge(v, vertices[(i+1) % 8]): rim[i]
                   for i, v in enumerate(vertices)})
    assert len(chords) == 2
    target[native.edge(vertices[1], vertices[5])] = rim[8]
    assert set(target) == {native.edge(v, w) for v, ws in new.items() for w in ws}
    assert all({target[native.edge(v, w)] for w in ws} == {1, 2, 3}
               for v, ws in new.items())
    assert literal(proof, 'pair') == [(0, 1), (0, 2), (1, 2)]
    paths = [Path(__file__).resolve(), INPUT, source, PROOF,
             LEAN/'L0DefectMonotoneTrap.lean', Path(kempe.__file__),
             Path(native.__file__), Path(native.construction.__file__),
             HERE/'check_l0_two_phase_selection.py']
    return {'native_endpoint_geometry': geometry, 'initial_word': list(field[-6:]),
            'all_three_initial_mates_checked_in_one_field': True,
            'actual_marked_source_cycles_edges': [len(X), len(Y)],
            'marked_pentagons': marked, 'marked_pockets': list(map(sorted, regions)),
            'pocket_intersection_pentagon': given['overlap_face'],
            'both_cross_connections_persist': True,
            'actual_current_repair_component_sizes': [len(X), len(repaired)],
            'terminal_word': list(terminal[-6:]), 'literal_rim_colour_witness': rim,
            'native_geometry_kernel_certified': False,
            'permanently_blocked_class_exhibited': False,
            'unrestricted_L0_refuted': False, 'universal_exchange_proved': False,
            'sha256': {str(p.relative_to(REPO)): hashlib.sha256(p.read_bytes()).hexdigest()
                       for p in paths}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    result = replay()
    if args.check:
        assert json.loads(RECEIPT.read_text()) == result
        print('Native two-curve counterexample and third-pair literal rim repair passed.')
    else:
        print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
