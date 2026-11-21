#!/usr/bin/env python3
"""Replay two saturated native controls with no post-ear triangle split.

The geometric triangle continuation has separate Lean proofs. These
controls check the limits of its supply from native guards alone.
Original five/six source reachability is not supplied or refuted.
"""
from collections import Counter
from itertools import combinations
import argparse
import json
from pathlib import Path

import networkx as nx
from check_cone_apex_readback import cone, flip, model, sphere


def annulus(inner, outer, word):
    i = j = 0
    faces = []
    for step in word:
        if step == 'A':
            faces.append((inner[(i+1) % len(inner)], inner[i % len(inner)],
                          outer[j % len(outer)]))
            i += 1
        else:
            assert step == 'B'
            faces.append((inner[i % len(inner)], outer[j % len(outer)],
                          outer[(j+1) % len(outer)]))
            j += 1
    assert i == len(inner) and j == len(outer)
    return faces


def four_ear_base():
    faces, border, _, _, inside = sphere()
    faces, _ = flip(faces, 209, 200)
    core = -2
    outside = [f for f in faces if f not in inside]
    target = outside+[(core, border[i], border[(i+1) % 10]) for i in range(10)]
    return target, core, [(11, 7), (12, 8), (13, 9), (14, 10)]


def five_ear_base():
    core = -2
    inner, middle = list(range(300, 311)), list(range(400, 412))
    cap, border = cone(100)
    first = 'B'+'AB'*11
    second = ''.join('A'*(1+(j in (0, 4)))+'B' for j in range(10))
    faces = [(core, inner[i], inner[(i+1) % 11]) for i in range(11)]
    faces += annulus(inner, middle, first)+annulus(middle, border, second)
    faces += [tuple(reversed(f)) for f in cap]
    return faces, core, [(301, 302), (303, 304), (305, 306), (307, 308), (309, 310)]


def insert_ears(faces, core, pairs):
    result = list(faces)
    ears = []
    for i, (a, b) in enumerate(pairs):
        hit = [f for f in result if set(f) == {core, a, b}]
        assert len(hit) == 1
        x, y, z = hit[0]
        ear = 1000+i
        assert all(ear not in f for f in result)
        result = [f for f in result if f != hit[0]]
        result += [(ear, x, y), (ear, y, z), (ear, z, x)]
        ears.append(ear)
    return result, set(ears)


def verify_control(base):
    target_faces, core, pairs = base()
    target = model(target_faces)
    G = target['graph']
    assert all(G.degree(v) in (5, 6) for v in G if v != core)
    assert G.degree(core) == len(pairs)+6
    assert sum(G.degree(v) % 2 for v in G if v != core) == len(pairs)+12
    facial = {frozenset(f) for f in target_faces}
    triangles = {frozenset((u, v, w)) for u in G for v in G[u]
                 for w in set(G[u]) & set(G[v])}
    assert triangles == facial
    # Every possible triangular separator is checked on this fixed map.
    for triangle in triangles:
        assert nx.is_connected(G.subgraph(set(G)-triangle))
    candidates = [(a, b) for a, b in combinations(sorted(G[core]), 2)
                  if G.has_edge(a, b) and G.degree(a) == G.degree(b) == 5]
    assert candidates
    parent_faces, ears = insert_ears(target_faces, core, pairs)
    parent = model(parent_faces)
    H = parent['graph']
    m = len(ears)
    assert m in (4, 5)
    assert H.degree(core) == 2*m+6
    assert {v for v in H if v != core and H.degree(v) == 3} == ears
    assert all(H.degree(v) in (3, 5, 6) for v in H if v != core)
    assert all(H.degree(v) >= 3 for v in H)
    assert sum(H.degree(v) % 2 for v in H if v != core) == 12
    assert all(H.degree(v) >= 5 for v in H if v != core and v not in H[core])
    assert all(H.degree(v) == 6 for e in ears for v in H[e] if v != core)
    assert all(not H.has_edge(e, f) for e, f in combinations(ears, 2))
    connectors = [set(H[e])-{core} for e in sorted(ears)]
    assert all(len(c) == 2 for c in connectors)
    assert all(not (a & b) for a, b in combinations(connectors, 2))
    alpha = lambda d: (d[0], not d[1])
    for d, v in parent['source'].items():
        if v == core and parent['source'][alpha(d)] in ears:
            after_two = parent['rho'][parent['rho'][d]]
            assert parent['source'][alpha(after_two)] not in ears
    # Simplicity is checked on actual dart incidences, not only adjacency.
    assert Counter(parent['source'].values()) == Counter(dict(H.degree()))
    assert Counter(target['source'].values()) == Counter(dict(G.degree()))
    assert len(parent['source'])-len(target['source']) == 6*m
    assert len(H) == len(G)+m
    # Deleting all inserted three-stars recovers the literal target.
    kept = {f for f in parent_faces if not ears.intersection(f)}
    for e in sorted(ears):
        ring = parent['rings'][e]
        assert len(ring) == 3
        kept.add(tuple(reversed(ring)))
    assert {frozenset(f) for f in kept} == facial
    oriented = lambda f: min(tuple(f[i:]+f[:i]) for i in range(3))
    assert {oriented(list(f)) for f in kept} == {oriented(list(f)) for f in target_faces}
    return {
        'parent_vertices': len(H), 'ears': m, 'parent_core_degree': H.degree(core),
        'parent_offcore_odd_vertices': 12, 'minimum_degree': 3,
        'offcore_degrees': sorted({H.degree(v) for v in H if v != core}),
        'remote_minimum_five': True, 'isolated_ears': True,
        'no_two_step_ear_pair': True, 'no_shared_connectors': True,
        'actual_simple_spherical_rotation': True,
        'postear_vertices': len(G), 'postear_core_degree': G.degree(core),
        'postear_offcore_odd_vertices': m+12,
        'postear_degree_counts': dict(sorted(Counter(dict(G.degree()).values()).items())),
        'postear_triangles': len(triangles), 'all_postear_triangles_facial': True,
        'two_five_core_triangles_checked': len(candidates),
        'separating_two_five_core_triangles': 0,
        'any_separating_triangle': False, 'actual_dart_drop': 6*m,
        'original_five_six_source_reachability_established': False,
        'original_five_six_source_reachability_refuted': False,
    }


def verify():
    return {
        'status': 'program_checked_native_triangle_supply_obstruction',
        'controls': [verify_control(four_ear_base), verify_control(five_ear_base)],
        'failed_implication': 'Saturated native degree, isolated-ear and '
            'separation guards imply a proper triangle split after all ears are deleted.',
        'scope': 'Two explicit native maps. Actual original five/six source '
            'interpretations are not supplied; the source colouring theorem '
            'and other joint operations are neither refuted nor proved.',
        'Lean_proved': False, 'colouring_table': False,
    }


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    result = verify()
    text = json.dumps(result, indent=2)+'\n'
    if args.output:
        args.output.write_text(text)
    print(text, end='')
