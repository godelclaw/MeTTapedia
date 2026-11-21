#!/usr/bin/env python3
"""Check the geometric and readback limits of one native hinge unfolding.

The source hinge supplier has separate Lean proofs. This native control
has no supplied original five/six interpretation. The test does not refute
joint recolouring or a compound decreasing operation.
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path

import networkx as nx
from check_cone_apex_readback import colour, model
from check_native_triangle_supply import five_ear_base, insert_ears


def replay():
    base, core, pairs = five_ear_base()
    faces, ears = insert_ears(base, core, pairs)
    original = model(faces)
    ring = original['rings'][core]
    choices = []
    for i, vertex in enumerate(ring):
        if vertex not in ears:
            continue
        path = [ring[(i+j) % len(ring)] for j in range(5)]
        if path[-1] in ears and not set(path[1:-1]) & ears:
            choices.append(path)
    assert len(choices) == 1
    path = choices[0]
    hinge = 5000
    assert hinge not in original['graph']
    sectors = {frozenset((core, a, b)) for a, b in zip(path, path[1:])}
    changed = []
    for face in faces:
        changed.append(tuple(hinge if v == core else v for v in face)
                       if frozenset(face) in sectors else face)
    assert sum(frozenset(face) in sectors for face in faces) == 4
    for endpoint in (path[0], path[-1]):
        forward = any(face[i] == hinge and face[(i+1) % 3] == endpoint
                      for face in changed for i in range(3))
        changed.append((core, endpoint, hinge) if forward else (core, hinge, endpoint))
    unfolded = model(changed)
    old, new = original['graph'], unfolded['graph']
    assert nx.is_connected(new)
    assert new.degree(hinge) == 6 and new.degree(core) == old.degree(core)-2
    assert all(new.degree(v) == old.degree(v)+1 for v in (path[0], path[-1]))
    assert all(new.degree(v) == old.degree(v) for v in old if v not in (core, path[0], path[-1]))
    assert len(unfolded['source']) == len(original['source'])+6
    old_odd = sum(old.degree(v) % 2 for v in old if v != core)
    new_odd = sum(new.degree(v) % 2 for v in new if v != core)
    assert (old_odd, new_odd) == (12, 10)
    project = lambda v: core if v == hinge else v
    projected = {frozenset((project(a), project(b))) for a, b in new.edges
                 if project(a) != project(b)}
    assert projected == {frozenset(edge) for edge in old.edges}
    assert nx.is_connected(new.subgraph([core, hinge]))
    # A complete field is checked, not a table of boundary possibilities.
    middle = path[2]
    assert old.has_edge(core, middle) and not new.has_edge(core, middle)
    field = colour(new, {core: 0, hinge: 1, middle: 0})
    assert field is not None
    assert all(field[a] != field[b] for a, b in new.edges)
    assert field[core] == field[middle]
    assert not all(field[a] != field[b] for a, b in old.edges)
    digest = hashlib.sha256(json.dumps(sorted(field.items())).encode()).hexdigest()
    return {
        'status': 'program_checked_one_native_hinge_unfold_control',
        'parent_vertices': len(old), 'unfolded_vertices': len(new),
        'parent_darts': len(original['source']), 'unfolded_darts': len(unfolded['source']),
        'dart_change': 6, 'strict_descent': False,
        'parent_core_degree': old.degree(core), 'unfolded_core_degree': new.degree(core),
        'parent_odd_outside': old_odd, 'unfolded_odd_outside': new_odd,
        'unfolded_degree_counts': dict(sorted(Counter(dict(new.degree()).values()).items())),
        'six_valent_hinge': hinge, 'sector': path,
        'actual_simple_spherical_rotations': True,
        'folding_the_hinge_recovers_the_exact_parent_graph': True,
        'complete_unfolded_field_checked': True, 'field_sha256': digest,
        'parent_edge_defeating_fixed_readback': [core, middle],
        'shared_colour_at_that_edge': field[core],
        'Lean_proved': False,
        'original_five_six_source_interpretation_supplied': False,
        'scope': 'Unfolding by itself adds six actual darts and a complete unfolded field '
                 'need not read back pointwise. A compound strict operation and joint '
                 'witness transport remain necessary; they are not refuted.',
    }


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    text = json.dumps(replay(), indent=2)+'\n'
    if args.output:
        args.output.write_text(text)
    print(text, end='')
