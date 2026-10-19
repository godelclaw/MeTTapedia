#!/usr/bin/env python3
"""Check the six-port Type-C P2 decision, with actual exterior witnesses.

No classical certificate, Four Colour theorem, or homology axiom is used.
The mathematical domain and classification are recorded in p2-classification.txt.
"""
import argparse
from collections import Counter
import hashlib
from itertools import combinations, permutations
import json
from pathlib import Path
import shutil
import subprocess

from check_p2_state_obstruction import c_input
from realize_cap import build, realize_obstruction
from reducers import from_ribbons, smaller_p2_representatives
from ribbon import CornerSolver, face_components, find_extension

HERE = Path(__file__).resolve().parent


def normalized(value):
    return json.loads(json.dumps(value))


def encoded(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':')).encode()


def literal_obstructions(data):
    """Every state has a self-adjacent face or an actual five-clique."""
    counts = Counter()
    witness_digest = hashlib.sha256()
    for state in range(32768):
        roots, adjacency = face_components(data['target_ribbons'], state, data['arcs'])
        if any(a == b for a, b in adjacency):
            counts['internal_topological_bridge'] += 1
            continue
        regions = [roots[a+1] for a, _ in data['arcs']]
        full = adjacency | {tuple(sorted((regions[a], regions[b])))
                            for a, b in data['outside_adjacency']}
        if any(a == b for a, b in full):
            counts['outside_topological_bridge'] += 1
            continue
        vertices = sorted({v for edge in full for v in edge})
        clique = next((q for q in combinations(vertices, 5)
                       if all(tuple(sorted(pair)) in full for pair in combinations(q, 2))), None)
        assert clique is not None
        counts['literal_K5'] += 1
        witness_digest.update(encoded((state, clique)))
    assert sum(counts.values()) == 32768
    return {'classification': dict(counts), 'clique_witness_sha256': witness_digest.hexdigest()}


def run(independent_c=None):
    library = json.loads((HERE/'p2-failed-caps.json').read_text())
    cases = library['caps']
    target = from_ribbons(library['target_ribbons'])
    assert target.nv == 8 and len(target.fields()) == 75
    solver = CornerSolver(tuple(map(tuple, library['target_ribbons'])))
    word_domain, diagrams = set(), []
    for case in cases:
        assert sorted(a for pair in case['matching'] for a in pair) == list(range(12))
        assert set(case['colours']) == {0, 1, 2}
        assert find_extension(solver, tuple(map(tuple, case['matching'])),
                              case['interactions'], tuple(case['colours']),
                              max_changed=None) is None
        for palette in permutations(range(3)):
            word_domain.add(tuple(palette[c] for c in case['boundary_word']))
        diagrams.append(build(case)[0])
    assert len(cases) == 16 and len(word_domain) == 96

    patches, family_counts = smaller_p2_representatives()
    empty, physical, by_size, shared = 0, 0, Counter(), {}
    sources, targets = [], []
    digest = hashlib.sha256()

    def realize(patch, ci):
        case = cases[ci]
        data, source, larger, cap = realize_obstruction(patch, case, diagrams[ci], target, [5, 5])
        return normalized(data), source, larger, cap

    for ci, case in enumerate(cases):
        patch = next(p for p in patches.values() if tuple(case['boundary_word']) in p.fields())
        shared[ci] = realize(patch, ci)[0]

    for mate, patch in sorted(patches.items()):
        fields = patch.fields()
        if not fields:
            empty += 1
            continue
        ci = next(i for i, c in enumerate(cases) if tuple(c['boundary_word']) in fields)
        data, source, larger, cap = realize(patch, ci)
        assert shared[ci] == data
        for obj in (mate, ci, source.rot, source.mate, source.corner,
                    cap['source_state'], larger.rot, larger.mate):
            digest.update(encoded(obj))
            digest.update(b'\n')
        physical += 1
        by_size[patch.nv] += 1
        sources.append(len(source.rot))
        targets.append(len(larger.rot))

    independent = []
    literal = {ci: literal_obstructions(data) for ci, data in sorted(shared.items())}
    if independent_c is not None:
        compiler = shutil.which('cc')
        assert compiler is not None
        independent_c.mkdir(parents=True, exist_ok=True)
        binary = independent_c/'exhaustive_state_check'
        subprocess.run([compiler, '-std=c11', '-O2', '-Wall', '-Wextra', '-Werror',
                        str(HERE/'exhaustive_state_check.c'), '-o', str(binary)], check=True)
        for ci, data in sorted(shared.items()):
            run = subprocess.run([str(binary)], input=c_input(data), text=True,
                                 capture_output=True, check=True)
            checked = json.loads(run.stdout)
            assert checked['extension'] is False and checked['examined'] == 32768
            assert checked['states_without_topological_bridge'] == (
                32768-literal[ci]['classification']['internal_topological_bridge'])
            assert checked['outside_topological_bridges'] == (
                literal[ci]['classification']['outside_topological_bridge'])
            control = subprocess.run([str(binary)],
                                     input=c_input(data, remove_outside_constraints=True),
                                     text=True, capture_output=True, check=True)
            assert json.loads(control.stdout)['extension'] is True
            independent.append({'cap': ci, **checked, 'positive_control': True})

    assert empty == 120 and physical == 1054 and len(patches) == 1174
    assert len(shared) == 16
    return {
        'schema': 1,
        'evidence': 'CONSTRUCTIVE_FINITE_PROGRAM_DECISION_WITH_CLASSIFICATION_ARGUMENT',
        'domain': 'Uniform six-ordered-port cubic plane Type-C disk reducers with fewer than eight internal vertices; nonempty Tait boundary relation.',
        'plain_state_reducible_in_this_domain': False,
        'fixed_outside_Kempe_state_reducible_in_this_domain': False,
        'boundary_relation_representatives': len(patches),
        'family_counts': family_counts,
        'empty_boundary_relations': empty,
        'physical_obstructed_representatives': physical,
        'physical_by_reducer_vertices': dict(sorted(by_size.items())),
        'shared_coloured_cap_patterns': len(cases),
        'bad_Tait_boundary_words': len(word_domain),
        'retained_reducer_rotations_and_ports_checked': True,
        'all_sources_proper_three_coloured': True,
        'all_source_plane_four_colourings_reconstructed': True,
        'all_graphs_connected_cubic_bridgeless_plane': True,
        'all_target_internal_faces': [5, 5],
        'strict_vertex_drop_range': [2, 8],
        'source_vertex_range': [min(sources), max(sources)],
        'target_vertex_range': [min(targets), max(targets)],
        'physical_construction_sha256': digest.hexdigest(),
        'literal_obstruction_classifications': literal,
        'total_literal_K5_states': sum(v['classification']['literal_K5'] for v in literal.values()),
        'independent_C': independent,
        'classification_kernel_formalized': False,
        'weak_P2_refuted': False,
        'Conjecture_3_disjunction_refuted': False,
        'unconditional_catalogue_entries_removed': 0,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--independent-c', type=Path, required=True,
                        help='Build directory for the separate exhaustive C verifier.')
    parser.add_argument('--check', type=Path)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    result = normalized(run(args.independent_c))
    if args.check:
        assert result == json.loads(args.check.read_text())
    if args.output:
        args.output.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
