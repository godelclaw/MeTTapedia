"""Replay two incompatible contacts on an existing native exterior.

No graph or colouring is generated. The contacts are read from the Lean
module and checked as whole current components in the two existing fields.
All red/blue phases are replayed only to expose their conflicting choices;
the proof of nonexistence of any common field is the uniform Lean fork law.
"""
from itertools import product
from pathlib import Path
import argparse
import hashlib
import json
import re

import check_l0_source_parity_return as source
from check_l0_pentagon_trap_extraction import components, proper, stars_of, switched

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PROOF = ROOT/'lean/mettapedia/Mettapedia/GraphTheory/FourColor/L0PhaseContactSynchronizationObstruction.lean'
RECEIPT = HERE/'l0-phase-contact-synchronization-replay.json'


def replay():
    original = source.replay()
    data = json.loads(source.INPUT.read_text())
    kept = set(map(int, data['smaller_rotation']))-set(data['path'])
    incidence = [set(e) & kept for e in data['exterior_edges']]
    stars = stars_of(incidence)
    c = tuple(data['initial_field'])
    first = data['return_history'][0]
    assert first['pair'] == [1, 2]
    assert frozenset(first['chain']) in components(c, (1, 2), incidence, stars)
    d = switched(c, (1, 2), set(first['chain']))
    assert proper(c, stars) and proper(d, stars)
    assert c[-6:] == (2, 3, 3, 2, 1, 1)
    assert d[-6:] == (1, 3, 3, 2, 1, 2)
    block = re.search(r'^def contacts\b.*?(?=^private theorem)',
                      PROOF.read_text(), re.MULTILINE | re.DOTALL).group()
    chains = [list(map(int, text.split(',')))
              for text in re.findall(r'(?<!!)\[([0-9, ]+)\]', block)]
    assert len(chains) == 2 and list(map(len, chains)) == [34, 34]
    supports = list(map(frozenset, chains))
    boundary = len(c)-6
    paths = sorted(components(c, (1, 2), incidence, stars),
                   key=lambda path: 0 if boundary in path else 1)
    assert len(paths) == 2
    assert [sorted(e-boundary for e in p if e >= boundary) for p in paths] == [[0, 5], [3, 4]]
    requirements = []
    for chain, support, field, pair in zip(chains, supports, (c, d), ((2, 3), (1, 3))):
        assert len(chain) == len(support)
        assert support in components(field, pair, incidence, stars)
        assert all(incidence[e] & incidence[f] for e, f in zip(chain, chain[1:]+chain[:1]))
        assert all(e < boundary for e in support)
        assert all(support & path for path in paths)
        colours = [{c[e] for e in support & path} for path in paths]
        assert all(len(cs) == 1 for cs in colours)
        requirements.append([next(iter(cs))-1 for cs in colours])
    assert requirements == [[1, 1], [1, 0]]
    assert 1 in supports[0] & supports[1] & paths[0]
    assert 3 in supports[0] & paths[1] and 5 in supports[1] & paths[1]
    assert incidence[3] & incidence[5] and c[3] != c[5]
    phases = []
    for bits in product((0, 1), repeat=2):
        field = c
        for bit, path in zip(bits, paths):
            if bit:
                field = switched(field, (1, 2), path)
        assert proper(field, stars)
        possible = [[list(pair) for pair in ((1, 3), (2, 3))
                     if support in components(field, pair, incidence, stars)]
                    for support in supports]
        assert not all(possible)
        phases.append({'bits': list(bits), 'eligible_pairs': possible})
    return {
        'native_endpoints': original['native_endpoints'],
        'ordered_six_distinct_sectors': original['ordered_six_distinct_sectors'],
        'retained_whole_closed_contacts': 2,
        'contacts_meet_both_boundary_red_blue_paths': True,
        'required_phase_bits_up_to_common_complement': requirements,
        'all_red_blue_phase_checks': phases,
        'incompatible_fork_edge_indices': [1, 3, 5],
        'common_phase_for_these_contacts_exists': False,
        'new_graph_inputs': 0,
        'new_initial_fields': 0,
        'colouring_or_history_search_used': False,
        'native_geometry_kernel_certified': False,
        'separate_literal_rim_repair_retained': original['target_colouring_checked_at_every_vertex'],
        'shortest_contact_path_fusion_refuted': False,
        'unrestricted_L0_or_permanently_trapped_class_refuted': False,
        'source_hashes': {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
                          for p in (Path(__file__), PROOF, source.INPUT)},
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
