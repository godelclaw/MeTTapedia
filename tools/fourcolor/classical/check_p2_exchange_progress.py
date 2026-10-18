"""Replay the finishing continuation of the saved growing exchange.

Only the existing source, one new component list from the Lean theorem,
and one rim witness are used. No graph, colouring or history search occurs.
The actual native geometry and 8-to-20 area change are program checked;
the compatible component history and rim extension are separately kernel
checked in L0ExchangeProgress.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re

from check_branched_constructor_repair import edge, expanded_layout, insert
from check_l0_facial_history_obstruction import components
from check_l0_union_confinement import replay as replay_growing

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
LEAN = ROOT / 'lean/mettapedia/Mettapedia/GraphTheory/FourColor'
RECEIPT = HERE / 'p2-exchange-progress-measurements.json'


def replay():
    previous = replay_growing()
    raw = json.loads((HERE / 'l0-source-parity-return-input.json').read_text())
    growing = json.loads((HERE / 'l0-union-confinement-input.json').read_text())
    rotation = {int(v): ns for v, ns in raw['smaller_rotation'].items()}
    path, ports = raw['path'], list(map(tuple, raw['ports']))
    kept = set(rotation) - set(path)
    exterior = list(map(tuple, raw['exterior_edges']))
    incidence = [set(e) & kept for e in exterior]
    stars = [{i for i, e in enumerate(incidence) if v in e} for v in sorted(kept)]

    def switched(field, pair, chosen):
        assert len(chosen) == len(set(chosen))
        assert set(chosen) in [set(c) for c in components(field, incidence, pair)]
        assert all(incidence[e] & incidence[f] for e, f in zip(chosen, chosen[1:]))
        result = tuple(sum(pair) - c if i in chosen else c for i, c in enumerate(field))
        assert all({result[e] for e in star} == {1, 2, 3} for star in stars)
        return result

    first = raw['return_history'][0]
    initial = tuple(raw['initial_field'])
    partner = switched(initial, tuple(first['pair']), first['chain'])
    current = switched(partner, tuple(c + 1 for c in growing['exchange_pair']),
                       growing['exchange_component'])
    assert current[-6:] == partner[-6:] == (1, 3, 3, 2, 1, 2)

    proof = (LEAN / 'L0ExchangeProgress.lean').read_text()
    literal = re.search(r'def continuation[^\n]*:=\s*\[([^]]*)\]', proof)[1]
    selected = list(map(int, literal.split(',')))
    assert {i - 78 for i in selected if i >= 78} == {4, 5}
    repaired = switched(current, (1, 2), selected)
    assert repaired[-6:] == (1, 3, 3, 2, 2, 1)

    # Recover the nine-edge witness from the exact Lean declaration, then
    # check the full larger graph, including every exterior seam edge.
    rim_text = re.search(r'theorem rim_extension[\s\S]*?!\[([^]]*)\]', proof)[1]
    palette = {'red': 1, 'blue': 2, 'purple': 3}
    rim = [palette[c.strip()] for c in rim_text.split(',')]
    layout = expanded_layout(path, ports)
    larger, vertices = insert(rotation, path, ports, layout)
    assert larger == {int(v): ns for v, ns in raw['larger_rotation'].items()}
    whole = dict(zip(exterior[:78], repaired[:78]))
    for p, (_, v) in enumerate(ports):
        whole[edge(vertices[layout[1][p]], v)] = repaired[78 + p]
    for i in range(8):
        whole[edge(vertices[i], vertices[(i + 1) % 8])] = rim[i]
    whole[edge(vertices[1], vertices[5])] = rim[8]
    assert set(whole) == {edge(v, w) for v, ns in larger.items() for w in ns}
    assert all({whole[edge(v, w)] for w in ns} == {1, 2, 3}
               for v, ns in larger.items())

    sources = [Path(__file__), HERE / 'l0-source-parity-return-input.json',
               HERE / 'l0-union-confinement-input.json',
               HERE / 'check_l0_union_confinement.py',
               HERE / 'check_l0_source_parity_return.py',
               HERE / 'check_branched_constructor_repair.py',
               HERE / 'check_l0_facial_history_obstruction.py']
    sources += [LEAN / (name + '.lean') for name in (
        'L0SourceParityReturnObstruction', 'L0UnionConfinementObstruction', 'L0RimCoclosure',
        'L0CanonicalObstruction', 'L0CanonicalExchangeLocks',
        'L0EndPortRigidity', 'L0ExchangeProgress', 'L0ExchangeProgressAudit')]
    return {
        'classification': 'KERNEL_CHECKED_UNLOCK_CONSUMERS_AND_SAVED_PHYSICAL_CONTINUATION',
        'allowed_axioms': ['propext', 'Classical.choice', 'Quot.sound'],
        'audit_roots': 14, 'audit_dependencies': 11677,
        'original_configuration_certificate_dependencies': 0,
        'complete_four_colour_used': False, 'P2Law_used': False,
        'P2Law_proved': False, 'P2Law_refuted': False,
        'uniform': {
            'four_middle_ports_fixed_implies_not_ready': True,
            'interior_rechoice_unrestricted': True,
            'successful_history_changes_a_middle_port': True,
            'actual_mate_mismatch_supplies_one_ready_switch': True,
            'preparation_and_literal_rim_reconstruction_compose': True,
            'actual_canonical_witness_consumer': True,
            'supply_of_mismatch_from_escape': False,
            'strict_descent_for_locked_escaping_exchange': False,
        },
        'saved_physical_continuation': {
            'source_vertices': len(rotation), 'larger_vertices': len(larger),
            'actual_current_component_switches': 3,
            'marked_area_before_after_program_checked': [
                previous['original_marked_faces'], previous['new_marked_faces']],
            'last_component_edges': len(selected), 'last_component_ports': [4, 5],
            'final_word': list(repaired[-6:]),
            'all_larger_vertices_have_three_different_colours': True,
            'native_geometry_kernel_proved': False,
            'whole_class_minimum_exhibited': False,
            'retained62_absence_claimed': False,
            'minimal_counterexample_claimed': False,
        },
        'joint_witness_probe': 'Completed negative; stopped; see p2-joint-cube-measurements.json.',
        'new_graph_inputs': 0, 'new_literal_exterior_colour_fields': 0,
        'new_component_lists': 1, 'new_colouring_or_history_search': False,
        'new_colouring_tables': 0, 'new_original_certificates': 0,
        'interfaces_and_bases': {
            'ordered_boundary_width': 6,
            'full_fields_and_actual_current_components_retained': True,
            'existing_finite_mate_classifications_reused': 2,
            'new_nonzero_endpoint_pairs_checked': 9,
            'new_canonical_words_checked_outside_ready': 2,
            'new_literal_component_edges': 12, 'new_rim_witness_edges': 9,
            'geometric_coverage_obligations_discharged': 0,
        },
        'fresh_frontend_seconds_rounded_from_build_log': {
            'L0EndPortRigidity': 9.2, 'L0ExchangeProgress': 18.0,
            'L0ExchangeProgressAudit': 6.0,
        },
        'regression': {
            'full_lane': 'PASS: 11719 jobs; changed dependencies and ResearchCheckpoint rebuilt.',
            'full_lane_wall_seconds': 746,
            'unconditional_classical': 'PASS: kernelComplete; 11 fresh module replays.',
            'unconditional_classical_wall_seconds': 66,
            'complete_classical_theorem_is_not_used_in_new_proofs': True,
        },
        'credited_catalogue_entries_removed': 0, 'credited_kernel_seconds_saved': 0,
        'build_commands': [
            'lake build Mettapedia.GraphTheory.FourColor.L0ExchangeProgressAudit',
            'lake build FourColorLane Mettapedia.GraphTheory.FourColor.ResearchCheckpoint',
            'lake build kernelComplete'],
        'sources': {str(p.relative_to(ROOT)): {
            'sha256': hashlib.sha256(p.read_bytes()).hexdigest(), 'bytes': p.stat().st_size}
            for p in sources},
    }


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    result = replay()
    if args.check:
        assert json.loads(RECEIPT.read_text()) == result, 'Saved receipt differs.'
    else:
        RECEIPT.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({k: result[k] for k in (
        'audit_roots', 'audit_dependencies', 'P2Law_proved', 'new_graph_inputs',
        'saved_physical_continuation')}))
