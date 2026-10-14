"""Replay a native obstruction to two colour-pair phases reaching Ready.

A phase may switch any subset of the actual current components, including
closed components. Its active graph is unchanged, so repeating that same
pair gives no additional phase endpoints. The test covers two successive
pair blocks, not arbitrary physical histories.

Two literal fields have the same six-port word. One has a checked partial
selection repair; the other misses Ready after every two-phase choice.
No graph census or complete exterior colouring enumeration is used here.
"""
from itertools import product
from pathlib import Path
import argparse
import hashlib
import json
import re

import check_l0_facial_history_obstruction as native

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
LEAN = REPO/'lean/mettapedia/Mettapedia/GraphTheory/FourColor'
PAIRS = [(1, 2), (1, 3), (2, 3)]


def rim_colours(w):
    if len(w) != 6 or any(c not in (1, 2, 3) for c in w): return None
    b = [0]
    for c in w: b.append(b[-1] ^ c)
    if b[-1] != 0: return None
    us = set(range(4))-{b[i] for i in (0, 1, 4, 5)}
    vs = set(range(4))-{b[i] for i in (1, 2, 3, 4)}
    for u in sorted(us):
        for v in sorted(vs):
            if u != v:
                return [u ^ b[1], v ^ b[1], v ^ b[2], v ^ b[3], v ^ b[4],
                        u ^ b[4], u ^ b[5], u ^ b[0], u ^ v]
    return None


def ready(w):
    if rim_colours(w) is not None: return True
    return any(tuple(w) in [(a, b, a, b, a, a), (a, b, b, b, a, b)]
               for a in (1, 2, 3) for b in (1, 2, 3) if a != b)


def replay():
    checked_native = native.replay()
    input_path = HERE/'l0-two-phase-selection-input.json'
    given = json.loads(input_path.read_text())
    source = HERE/given['source_fixture']
    assert hashlib.sha256(source.read_bytes()).hexdigest() == given['source_sha256']
    case = json.loads(source.read_text())
    old = {int(v): list(ws) for v, ws in case['smaller_rotation'].items()}
    new = {int(v): list(ws) for v, ws in case['larger_rotation'].items()}
    path = case['path']; ports = case['ports']
    retained = sorted(set(old)-set(path)); label = {v: i for i, v in enumerate(retained)}
    edges = sorted({native.edge(u, v) for u in retained for v in old[u] if v in retained})
    inc = [{label[u], label[v]} for u, v in edges]+[{label[v]} for _, v in ports]
    encoded = re.search(r'^def inc[^\n]+', (LEAN/'L0DefectMonotoneTrap.lean').read_text(), re.MULTILINE).group()
    assert [set(map(int, a.split(','))) for a in re.findall(r'\{([0-9, ]+)\}', encoded)] == inc
    stars = [{e for e, vs in enumerate(inc) if v in vs} for v in range(len(retained))]
    assert all(len(s) == 3 for s in stars)
    adjacency = [{f for v in vs for f in stars[v] if f != e} for e, vs in enumerate(inc)]
    def proper(state): return all({state[e] for e in s} == {1, 2, 3} for s in stars)
    def components(state, pair):
        unseen = {e for e, c in enumerate(state) if c in pair}; parts = []
        while unseen:
            seed = min(unseen); part = {seed}; queue = [seed]
            for e in queue:
                for f in sorted(adjacency[e]):
                    if f in unseen and f not in part: part.add(f); queue.append(f)
            unseen -= part; parts.append(frozenset(part))
        return parts
    def switched(state, pair, selected):
        following = tuple(sum(pair)-c if e in selected else c for e, c in enumerate(state))
        assert proper(following)
        return following
    def phases(state):
        for pair in PAIRS:
            parts = components(state, pair)
            for mask in range(1 << len(parts)):
                selected = set().union(*(p for j, p in enumerate(parts) if mask >> j & 1))
                following = switched(state, pair, selected)
                # Every subsequent switch in this pair acts on the same
                # partition. These endpoints are closed under the pair.
                assert set(components(following, pair)) == set(parts)
                yield following

    good = tuple(given['partial_selection_input'])
    bad = tuple(given['two_phase_obstruction_input'])
    assert good[-6:] == bad[-6:] and good != bad and proper(good) and proper(bad)
    for state in [good, bad]:
        w = state[-6:]; x0 = w[0] ^ w[5]; x1 = x0 ^ w[4]; x2 = x1 ^ w[1]
        full = dict(zip(edges, state)); full.update({native.edge(u, v):w[p] for p, (u, v) in enumerate(ports)})
        full.update({native.edge(path[i], path[i+1]):c for i, c in enumerate([x0, x1, x2])})
        assert all({full[native.edge(u, v)] for v in ws} == {1, 2, 3} for u, ws in old.items())
        assert not ready(w)

    first = list(phases(bad)); second = []; schedules = 0
    assert all(not ready(s[-6:]) for s in first)
    for middle in first:
        for final in phases(middle):
            schedules += 1; second.append(final)
            assert not ready(final[-6:])
    assert schedules == 352 and len(set(first)) == 14 and len(set(second)) == 179

    # Replay the successful input through complete shared fields.
    current = good; history = []
    for command in given['partial_selection_actual_steps']:
        pair = tuple(command['pair']); selected = frozenset(command['component_edge_indices'])
        assert selected in components(current, pair)
        current = switched(current, pair, selected); history.append(current)
    assert len(history) == 2 and rim_colours(current[-6:]) is not None

    # Interpret the second component as a proper subset of the full face
    # region boundary in the same intermediate field.
    faces = native.facewalk(old); which = {d: i for i, f in enumerate(faces) for d in f}
    dual_edges = [(which[u, v], which[v, u]) for u, v in edges+list(map(tuple, ports))]
    dual_adj = {i: set() for i in range(len(faces))}; index = {}
    for e, (u, v) in enumerate(dual_edges):
        dual_adj[u].add(v); dual_adj[v].add(u); index[native.edge(u, v)] = e
    middle = history[0]; potential = {0: 0}; queue = [0]
    for u in queue:
        for v in sorted(dual_adj[u]):
            c = potential[u] ^ middle[index[native.edge(u, v)]]
            if v in potential: assert potential[v] == c
            else: potential[v] = c; queue.append(v)
    boundary = [which[u, v] for u, v in ports]
    root = boundary[1]; face_pair = {potential[root], 0}; assert len(face_pair) == 2
    region = {root}; queue = [root]
    for u in queue:
        for v in sorted(dual_adj[u]):
            if potential[v] in face_pair and v not in region: region.add(v); queue.append(v)
    cut = {e for e, (u, v) in enumerate(dual_edges) if (u in region) != (v in region)}
    command = given['partial_selection_actual_steps'][1]
    selected = set(command['component_edge_indices']); pair = tuple(command['pair'])
    assert selected < cut and all(middle[e] in pair for e in cut)
    assert all(not(p & cut) or p <= cut for p in components(middle, pair))
    full_region_result = switched(middle, pair, cut)
    assert not ready(full_region_result[-6:])

    # Complete the actual larger rotation, including every core edge.
    completion = rim_colours(current[-6:])
    owners = [new[v][old[v].index(u)] for u, v in ports]
    core = set(new)-set(retained)
    vertices = [owners[0], None, owners[1], owners[2], owners[3], None, owners[4], owners[5]]
    extra = core-set(owners)
    vertices[1] = next(v for v in extra if vertices[0] in new[v] and vertices[2] in new[v])
    vertices[5] = next(v for v in extra if v != vertices[1])
    target = dict(zip(edges, current))
    target.update({native.edge(owners[p],v):current[len(edges)+p] for p, (_,v) in enumerate(ports)})
    target.update({native.edge(vertices[i],vertices[(i+1)%8]):completion[i] for i in range(8)})
    target[native.edge(vertices[1],vertices[5])] = completion[8]
    assert set(target) == {native.edge(u,v) for u,vs in new.items() for v in vs}
    assert all({target[native.edge(u,v)] for v in vs} == {1,2,3} for u,vs in new.items())

    # An independent interface cross-check uses the original literal edge
    # reconstruction formula, not the face-list criterion above.
    for w in product((1,2,3),repeat=6):
        assert (rim_colours(w) is not None) == (native.rim(w) is not None)
    assert sum(ready(w) for w in product((1,2,3),repeat=6)) == 87
    paths = [Path(__file__).resolve(), input_path, source, Path(native.__file__),
             LEAN/'L0FacialHistoryObstruction.lean',
             LEAN/'L0DefectMonotoneTrap.lean', LEAN/'L0RimCoclosure.lean']
    return {'native_endpoint_vertices':checked_native['endpoint_vertices'],
            'shared_initial_port_word':list(good[-6:]),
            'literal_smaller_colourings_checked':2,
            'partial_repair_actual_component_switches':len(history),
            'partial_repair_literal_larger_colouring_checked':True,
            'swapping_full_second_region_misses_Ready':True,
            'all_two_phase_schedules_checked':schedules,
            'first_distinct_complete_fields':len(set(first)),
            'second_distinct_complete_fields':len(set(second)),
            'all_two_phase_endpoints_miss_Ready':True,
            'pair_component_partitions_preserved':True,
            'Ready_interface_cross_check_words':729,
            'complete_exterior_colour_space_enumerated':False,
            'unrestricted_L0_refuted':False,'kernel_result_claimed':False,
            'sha256':{str(p.relative_to(REPO)):hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args(); result = replay()
    if args.check:
        saved = json.loads((HERE/'l0-two-phase-selection-measurements.json').read_text())
        assert saved['program_result'] == result
        print('Two-phase replay passed: native complete fields, all current component unions, closed components, exact Ready domain and literal partial-selection repair. No all-history obstruction claimed.')
    else: print(json.dumps(result, indent=2))


if __name__ == '__main__': main()
