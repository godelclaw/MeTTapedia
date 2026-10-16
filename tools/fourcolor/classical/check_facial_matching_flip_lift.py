"""Replay valid facial matching-flip lifts on the preserved native source.

The existing complete field is used without a colouring or history search.
Each matching-alternating hexagon is checked. An even complementary
two-factor supplies a deterministic proper endpoint, and whole current
components prepare, flip and transport to that endpoint. Odd complements
are retained as rejected matching moves. Every source switch also projects
to actual current components of the cut-open exterior.
"""
from pathlib import Path
import argparse
import hashlib
import json

from check_branched_constructor_repair import edge, old_path_field
from check_l0_facial_history_obstruction import components, facewalk
from check_l0_source_parity_return import replay as source_replay

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
INPUT = HERE / 'l0-source-parity-return-input.json'
RECEIPT = HERE / 'facial-matching-flip-lift-replay.json'


def complementary_cycles(rotation, matching):
    adjacent = {v: sorted(w for w in ws if edge(v, w) not in matching)
                for v, ws in rotation.items()}
    assert all(len(ws) == 2 for ws in adjacent.values())
    seen, cycles = set(), []
    for root in sorted(rotation):
        if root in seen:
            continue
        cycle, previous, current = [root], root, adjacent[root][0]
        while current != root:
            assert current not in cycle
            cycle.append(current)
            previous, current = current, next(w for w in adjacent[current] if w != previous)
        seen.update(cycle)
        cycles.append(cycle)
    assert seen == set(rotation)
    return cycles


def lift(rotation, path, physical, initial, passive, hexagon, endpoint):
    """Reach this complete endpoint and replay its literal restriction."""
    ports = [(v, w) if v in path else (w, v) for v, w in physical[-6:]]
    source = dict(zip(physical, initial)) | old_path_field(path, ports, initial[-6:])
    edges = physical + [edge(a, b) for a, b in zip(path, path[1:])]
    indices = {e: i for i, e in enumerate(edges)}
    assert len(indices) == len(edges)
    assert set(edges) == {edge(v, w) for v, ws in rotation.items() for w in ws}
    full, target = (tuple(c[e] for e in edges) for c in (source, endpoint))
    incidence = list(map(set, edges))
    kept = set(rotation) - set(path)
    exterior_incidence = [set(e) & kept for e in physical]
    r, p = [a for a in (1, 2, 3) if a != passive]

    def proper(c):
        return all({c[indices[edge(v, w)]] for w in ws} == {1, 2, 3}
                   for v, ws in rotation.items())

    assert proper(full) and proper(target)
    assert hexagon in [{edge(*d) for d in f} for f in facewalk(rotation) if len(f) == 6]
    matching = {e for e, a in source.items() if a == passive}
    flipped = matching ^ hexagon
    assert len(hexagon & matching) == 3
    assert {e for e, a in endpoint.items() if a == passive} == flipped
    current, projected = full, initial
    source_steps = exterior_steps = 0

    def switch(pair, chosen):
        nonlocal current, projected, source_steps, exterior_steps
        chosen = set(chosen)
        assert chosen in list(map(set, components(current, incidence, pair)))
        visible = chosen & set(range(len(physical)))
        pieces = [set(c) for c in components(projected, exterior_incidence, pair)
                  if set(c) & visible]
        assert set().union(*pieces) == visible
        for piece in pieces:
            assert piece in list(map(set, components(projected, exterior_incidence, pair)))
            projected = tuple(sum(pair)-a if i in piece else a for i, a in enumerate(projected))
            exterior_steps += 1
        current = tuple(sum(pair)-a if i in chosen else a for i, a in enumerate(current))
        assert proper(current) and current[:len(physical)] == projected
        source_steps += 1

    face_indices = {indices[e] for e in hexagon}
    pair = (r, p)
    for component in list(map(set, components(current, incidence, pair))):
        meeting = component & face_indices
        if not meeting:
            continue
        assert len({current[e] for e in meeting}) == 1
        if current[min(meeting)] == p:
            switch(pair, component)
    assert {current[e] for e in face_indices} == {r, passive}
    switch((r, passive), face_indices)
    assert {edges[i] for i, a in enumerate(current) if a == passive} == flipped
    for component in list(map(set, components(current, incidence, pair))):
        if any(current[e] != target[e] for e in component):
            assert all(target[e] == sum(pair)-current[e] for e in component)
            switch(pair, component)
    assert current == target and projected == target[:len(physical)]
    return source_steps, exterior_steps


def replay():
    native = source_replay()
    raw = json.loads(INPUT.read_text())
    rotation = {int(v): ws for v, ws in raw['smaller_rotation'].items()}
    physical = list(map(tuple, raw['exterior_edges']))
    path, ports = raw['path'], raw['ports']
    initial = tuple(raw['initial_field'])
    source = dict(zip(physical, initial)) | old_path_field(path, ports, initial[-6:])
    rows = []
    for passive in (1, 2, 3):
        r, p = [a for a in (1, 2, 3) if a != passive]
        matching = {e for e, a in source.items() if a == passive}
        for fid, face in enumerate(facewalk(rotation)):
            hexagon = {edge(*d) for d in face}
            if len(face) != 6 or len(hexagon & matching) != 3:
                continue
            assert all(sum(v in e for e in hexagon & matching) == 1 for v, _ in face)
            flipped = matching ^ hexagon
            assert all(sum(v in e for e in flipped) == 1 for v in rotation)
            cycles = complementary_cycles(rotation, flipped)
            row = {'passive_colour': passive, 'face': fid,
                   'complement_lengths': sorted(map(len, cycles))}
            if any(len(c) % 2 for c in cycles):
                row.update(valid_endpoint=False, obstruction='odd complementary cycle')
                rows.append(row)
                continue
            endpoint = {e: passive for e in flipped}
            for circuit in cycles:
                for i, (a, b) in enumerate(zip(circuit, circuit[1:] + circuit[:1])):
                    endpoint[edge(a, b)] = (r, p)[i % 2]
            source_steps, exterior_steps = lift(rotation, path, physical, initial,
                                                passive, hexagon, endpoint)
            row.update(valid_endpoint=True, source_switches=source_steps,
                       projected_exterior_switches=exterior_steps,
                       exact_complete_endpoint=True)
            rows.append(row)
    proofs = ROOT / 'lean/mettapedia/Mettapedia/GraphTheory/FourColor'
    return {'kind': 'deterministic valid-face-flip and actual-component replay',
            'input_sha256': hashlib.sha256(INPUT.read_bytes()).hexdigest(),
            'proof_sha256': {name: hashlib.sha256((proofs / name).read_bytes()).hexdigest()
                             for name in ('JointMatchingPhase.lean', 'FacialMatchingFlipLift.lean')},
            'native_endpoints': native['native_endpoints'], 'rows': rows,
            'new_graph_inputs': 0, 'new_initial_fields': 0, 'new_class_tables': 0,
            'scope': 'The Lean theorem lifts every valid facial hexagon matching flip. The replay constructs endpoints on the existing source and checks complete source and exterior histories. It supplies no universally useful flip.',
            'native_successful_choice_supplied': False, 'universal_L0_refuted': False}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    result = replay()
    if args.check:
        assert result == json.loads(RECEIPT.read_text()), 'Replay receipt differs.'
    else:
        RECEIPT.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({'matching_alternating_faces': len(result['rows']),
                      'valid_flips_lifted': sum(row['valid_endpoint'] for row in result['rows']),
                      'odd_complements_rejected': sum(not row['valid_endpoint'] for row in result['rows']),
                      'native_successful_choice_supplied': False}))


if __name__ == '__main__':
    main()
