"""Refute a single-valid-matching-flip L0 selector on a preserved native field.

For every matching-alternating facial hexagon, enumerate every proper
complete endpoint of its isolated passive-matching flip. An even residual
circuit has exactly two phases; an odd circuit has none. Every admitted
endpoint has a replayed source and exterior Kempe history. After each,
test every union of current components of each colour pair, including
closed components. This tests one specified operation, not a class search.
"""
from itertools import product
from pathlib import Path
import argparse
import hashlib
import json
import re

from check_branched_constructor_repair import edge, old_path_field, proper
from check_facial_matching_flip_lift import complementary_cycles, lift
from check_l0_facial_history_obstruction import components, facewalk
from check_l0_two_phase_selection import ready, rim_colours, replay as two_phase_replay

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
INPUT = HERE / 'l0-two-phase-selection-input.json'
RECEIPT = HERE / 'l0-valid-flip-selection-replay.json'
PROOF = ROOT / 'lean/mettapedia/Mettapedia/GraphTheory/FourColor/L0HexagonExchangeExample.lean'


def phase_endpoints(field, incidence):
    """All endpoints of an arbitrary-length block using one fixed pair."""
    for pair in ((1, 2), (1, 3), (2, 3)):
        parts = list(map(set, components(field, incidence, pair)))
        assert sum(map(len, parts)) == len(set().union(*parts))
        for mask in range(1 << len(parts)):
            chosen = set().union(*(p for i, p in enumerate(parts) if mask >> i & 1))
            following = tuple(sum(pair)-a if e in chosen else a for e, a in enumerate(field))
            assert set(map(frozenset, components(following, incidence, pair))) == set(map(frozenset, parts))
            yield following


def replay():
    native = two_phase_replay()
    given = json.loads(INPUT.read_text())
    source_file = HERE / given['source_fixture']
    assert hashlib.sha256(source_file.read_bytes()).hexdigest() == given['source_sha256']
    raw = json.loads(source_file.read_text())
    rotation = {int(v): ws for v, ws in raw['smaller_rotation'].items()}
    path, ports = raw['path'], raw['ports']
    kept = set(rotation)-set(path)
    physical = sorted({edge(v, w) for v in kept for w in rotation[v] if w in kept})
    physical += [edge(*p) for p in ports]
    incidence = [set(e) & kept for e in physical]
    stars = [{e for e, vs in enumerate(incidence) if v in vs} for v in kept]
    initial = tuple(given['two_phase_obstruction_input'])
    inside = old_path_field(path, ports, initial[-6:])
    assert inside is not None
    source = dict(zip(physical, initial)) | inside
    assert proper(rotation, source) and not ready(initial[-6:])
    proof = PROOF.read_text()
    encoded = re.search(r'^def initialAssignment[^\n]+!\[([0-9, ]+)\]', proof, re.MULTILINE)
    assert tuple(1+int(c) for c in encoded[1].split(',')) == initial
    rows, all_endpoints, all_final = [], set(), set()
    for passive in (1, 2, 3):
        r, p = [a for a in (1, 2, 3) if a != passive]
        matching = {e for e, c in source.items() if c == passive}
        for fid, face in enumerate(facewalk(rotation)):
            hexagon = {edge(*d) for d in face}
            if len(face) != 6 or len(hexagon & matching) != 3:
                continue
            flipped = matching ^ hexagon
            assert all(sum(v in e for e in flipped) == 1 for v in rotation)
            cycles = complementary_cycles(rotation, flipped)
            row = {'passive_colour': passive, 'face': fid,
                   'complement_lengths': sorted(map(len, cycles))}
            if any(len(c) % 2 for c in cycles):
                row.update(valid=False, proper_endpoints=0)
                rows.append(row)
                continue
            endpoints, final = set(), set()
            choices = source_steps = exterior_steps = 0
            # With the matching fixed, the remaining colours alternate
            # independently on these disjoint circuits. This exhausts all
            # proper complete endpoints, not just a preferred colouring.
            for phases in product((0, 1), repeat=len(cycles)):
                endpoint = {e: passive for e in flipped}
                for phase, circuit in zip(phases, cycles):
                    for j, (a, b) in enumerate(zip(circuit, circuit[1:]+circuit[:1])):
                        endpoint[edge(a, b)] = (r, p)[(j+phase) % 2]
                assert proper(rotation, endpoint)
                view = tuple(endpoint[e] for e in physical)
                assert view not in endpoints and not ready(view[-6:])
                endpoints.add(view)
                s, e = lift(rotation, path, physical, initial, passive, hexagon, endpoint)
                source_steps += s
                exterior_steps += e
                for following in phase_endpoints(view, incidence):
                    choices += 1
                    assert all({following[e] for e in star} == {1, 2, 3} for star in stars)
                    assert not ready(following[-6:])
                    final.add(following)
            assert len(endpoints) == 2**len(cycles)
            all_endpoints.update(endpoints)
            all_final.update(final)
            row.update(valid=True, proper_endpoints=len(endpoints),
                       final_pair_phase_choices=choices, distinct_final_fields=len(final),
                       source_switches_replayed=source_steps,
                       exterior_switches_replayed=exterior_steps,
                       every_endpoint_and_final_phase_misses_Ready=True)
            rows.append(row)
    assert len(rows) == 4 and sum(r['proper_endpoints'] for r in rows) == 20
    assert sum(r.get('final_pair_phase_choices', 0) for r in rows) == 616
    # Reuse the existing literal three-step repair, which changes to a
    # different matching before its final phase. It is outside this failed
    # selector. All actual current components are recomputed here.
    current = initial
    for name, pair in [('afterHexChain', (1, 3)), ('afterPathChain', (1, 2)),
                       ('finishedChain', (1, 3))]:
        encoded = re.search(r'^def '+name+r'[^\n]+\[([0-9, ]+)\]', proof, re.MULTILINE)
        chosen = set(map(int, encoded[1].split(',')))
        assert chosen in list(map(set, components(current, incidence, pair)))
        current = tuple(sum(pair)-a if e in chosen else a for e, a in enumerate(current))
        assert all({current[e] for e in star} == {1, 2, 3} for star in stars)
    assert ready(current[-6:]) and rim_colours(current[-6:]) is not None
    files = [Path(__file__).resolve(), INPUT, source_file, PROOF,
             HERE/'check_facial_matching_flip_lift.py', HERE/'check_l0_two_phase_selection.py']
    return {'kind': 'exhaustive single-valid-facial-matching-flip selector obstruction',
            'native_endpoint_vertices': native['native_endpoint_vertices'],
            'rows': rows, 'distinct_proper_flip_endpoints': len(all_endpoints),
            'distinct_final_phase_fields': len(all_final),
            'existing_literal_repair_actual_switches': 3,
            'new_graph_inputs': 0, 'new_initial_fields': 0, 'stored_colouring_table_bytes': 0,
            'exterior_class_enumerated': False, 'kernel_obstruction_claimed': False,
            'universal_L0_refuted': False, 'whole_class_minimum_refuted': False,
            'scope': 'Refutes selection by one isolated valid facial hexagon matching flip, any proper complete endpoint, then one arbitrary-length colour-pair phase. Every endpoint is physically reachable, but all these final phases miss Ready. The existing unrestricted repair succeeds.',
            'sha256': {str(f.relative_to(ROOT)): hashlib.sha256(f.read_bytes()).hexdigest() for f in files}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    result = replay()
    if args.check:
        assert result == json.loads(RECEIPT.read_text()), 'Replay receipt differs.'
    else:
        RECEIPT.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({k: result[k] for k in ('distinct_proper_flip_endpoints',
          'distinct_final_phase_fields', 'existing_literal_repair_actual_switches',
          'universal_L0_refuted')}))


if __name__ == '__main__':
    main()
