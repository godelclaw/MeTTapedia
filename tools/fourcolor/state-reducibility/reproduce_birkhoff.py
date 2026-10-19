#!/usr/bin/env python3
"""Reproduce the finite Birkhoff-diamond calculation of arXiv:2412.18558v1.

No Mathematica runtime, upstream binary dataset, classical reducibility
certificate or Four Colour theorem is used. This is a finite program check;
the universal cap interpretation and state-to-plane soundness are not Lean
theorems here. See README.md for the proof dependencies and exact scope.
"""
from __future__ import annotations

import argparse
import base64
from collections import Counter
import hashlib
import json
from pathlib import Path

from caps import enumerate_caps, colour_cap
from ribbon import (BIRKHOFF_DIAMOND, BIRKHOFF_REDUCER, CornerSolver,
                    face_components, find_extension, three_extends,
                    validate_patch, verify_witness)


def digest(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True,
                          separators=(',', ':')).encode()).hexdigest()


def reproduce():
    shapes, counts = enumerate_caps(notebook_v1=True)
    geometry = validate_patch(BIRKHOFF_DIAMOND)
    reducer_geometry = validate_patch(BIRKHOFF_REDUCER)
    assert counts == {'basic_caps': 130, 'candidate_caps': 43707,
                      'filtered_caps': 34179}
    assert geometry == {'vertices': 12, 'edges': 21, 'spokes': 6,
                        'state_space': 2097152}
    assert reducer_geometry == {'vertices': 2, 'edges': 6, 'spokes': 6,
                                'state_space': 64}
    roots, adjacency = face_components(BIRKHOFF_DIAMOND, 0)
    assert all(a != b for a, b in adjacency)
    components = {r: [i for i in range(1, len(roots)) if roots[i] == r]
                  for r in set(roots[1:])}
    interior_lengths = sorted(len(p) for p in components.values()
                              if all(i > 12 for i in p))
    assert interior_lengths == [5, 5, 5, 5]

    solver = CornerSolver(BIRKHOFF_DIAMOND)
    proper_caps = compatible_caps = total = 0
    cases, witnesses, lookup, indices = [], [], {}, []
    changed_histogram = Counter()
    for shape in shapes:
        candidates = []
        for word, different in colour_cap(shape):
            reducer_state = next((s for s in range(64)
                                  if three_extends(BIRKHOFF_REDUCER, s,
                                                   shape.arcs, word)), None)
            candidates.append((word, different, reducer_state))
        for interactions in shape.caps:
            words = [(w, s) for w, d, s in candidates if not interactions & ~d]
            proper_caps += bool(words)
            compatible = [(w, s) for w, s in words if s is not None]
            compatible_caps += bool(compatible)
            for word, reducer_state in compatible:
                total += 1
                result = find_extension(solver, shape.arcs, interactions, word)
                assert result is not None, (shape.arcs, interactions, word)
                state, labels = result
                if result not in lookup:
                    lookup[result] = len(witnesses)
                    witnesses.append(result)
                indices.append(lookup[result])
                cases.append((shape.arcs, interactions, word, reducer_state))
                changed = verify_witness(BIRKHOFF_DIAMOND, shape.arcs,
                                         interactions, word, state, labels)
                changed_histogram[len(changed)] += 1
    assert (proper_caps, compatible_caps, total) == (14602, 3744, 7210)

    # Check the entire output again by literal strand tracing, with no solver.
    for (arcs, interactions, word, reducer_state), index in zip(cases, indices):
        assert three_extends(BIRKHOFF_REDUCER, reducer_state, arcs, word)
        state, labels = witnesses[index]
        verify_witness(BIRKHOFF_DIAMOND, arcs, interactions, word, state, labels)

    # A changed twist must be rejected: its strands join different face colours.
    arcs, interactions, word, _ = cases[0]
    state, labels = witnesses[indices[0]]
    try:
        verify_witness(BIRKHOFF_DIAMOND, arcs, interactions, word, state ^ 1, labels)
    except AssertionError:
        pass
    else:
        raise AssertionError('The checker accepted a corrupted twist witness.')

    geometric, strict_counts = enumerate_caps()
    strict = {(s.arcs, m) for s in geometric for m in s.caps}
    original = {(s.arcs, m) for s in shapes for m in s.caps}
    assert strict <= original and len(original - strict) == 162
    used = {(arcs, m) for arcs, m, _, _ in cases}
    assert not (original - strict) & used
    # Search output is shared by actual joint cases, never independent marginals.
    assert len(witnesses) < 256
    certificate = {
        'schema': 1,
        'case_sha256': digest(cases),
        'case_count': len(cases),
        'witnesses': witnesses,
        'witness_indices_base64': base64.b64encode(bytes(indices)).decode(),
    }
    receipt = {
        'schema': 1,
        'evidence': 'INDEPENDENT_FINITE_PROGRAM_REPRODUCTION',
        'source': 'https://arxiv.org/abs/2412.18558v1',
        'attribution': 'Scott Baldridge and Ben McCarty, Proposition 5.1 and ancillary notebooks.',
        'cap_counts': counts,
        'three_colourable_caps': proper_caps,
        'reducer_compatible_caps': compatible_caps,
        'coloured_reducer_caps': total,
        'diamond_geometry': geometry,
        'reducer_geometry': reducer_geometry,
        'diamond_internal_face_lengths': interior_lengths,
        'verified_extension_witnesses': len(cases),
        'distinct_shared_witnesses': len(witnesses),
        'changed_arc_histogram': {str(k): v for k, v in sorted(changed_histogram.items())},
        'corrupted_twist_rejected': True,
        'geometric_filter_caps': strict_counts['filtered_caps'],
        'notebook_extra_caps': len(original - strict),
        'extra_caps_used_by_reducer': 0,
        'case_sha256': digest(cases),
        'certificate_sha256': digest(certificate),
        'enumeration_method': '130 normalized cap shapes; all 64 reducer states; complete corner-domain search over the 21-bit diamond cube, with literal witness verification.',
        'all_2097152_states_materialized': False,
        'Lean_kernel_certificate': False,
        'P2_test': False,
        'unconditional_catalogue_entries_removed': 0,
    }
    return receipt, certificate


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts', type=Path,
                        help='Write the receipt and compact shared-witness output here.')
    parser.add_argument('--check', type=Path, help='Compare with a saved receipt.')
    args = parser.parse_args()
    receipt, certificate = reproduce()
    if args.check:
        assert receipt == json.loads(args.check.read_text())
    if args.artifacts:
        args.artifacts.mkdir(parents=True, exist_ok=True)
        for name, value in [('birkhoff-reproduction.json', receipt),
                            ('birkhoff-witnesses.json', certificate)]:
            (args.artifacts / name).write_text(json.dumps(value, indent=2) + '\n')
    print(json.dumps(receipt, indent=2))


if __name__ == '__main__':
    main()
