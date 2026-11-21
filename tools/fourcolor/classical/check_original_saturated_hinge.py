#!/usr/bin/env python3
"""Construct one five/six source for the saturated five-ear hinge control.

Every modification uses literal oriented triangles. The final source has
an exact connected single-core quotient, the low-odd ancestry property,
and degree-six originals at every native three-ear. Thus source admission
alone does not supply a pair of original pentagons at a hinge. The core
has twelve vertices and is not claimed to contain an initial wheel cluster.
No colouring search, residual enumeration or boundary table is used.
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path

import networkx as nx
from check_cone_apex_readback import model
from check_original_flat_contact import initial, four_fold
from check_native_adaptive_triangle import alpha, stats, restrict, cycles
from check_supplied_fan_geometry import capped_cylinder, native
from check_native_triangle_supply import five_ear_base, insert_ears, verify_control


SPLITS = [
    (-2, [1000, 5000, 1004, 5004], 6000),
    (-2, [6000, 5004, 1003, 5003], 6001),
    (-2, [6001, 5003, 1002, 5002], 6002),
    (-2, [6002, 5002, 1001, 5001], 6003),
    (5002, [1001, 6003, 6002, 1002], 6004),
    (5004, [1003, 6001, 6000, 1004], 6005),
]


def oriented(face):
    return min(tuple(face[i:]+face[:i]) for i in range(3))


def split_vertex(faces, vertex, path, new):
    """Expose one consecutive sector and retain its two endpoint triangles."""
    current = model(faces)
    assert vertex in current['graph'] and new not in current['graph']
    ring = current['rings'][vertex]
    start = ring.index(path[0])
    assert path == [ring[(start+i) % len(ring)] for i in range(len(path))]
    assert len(set(path)) == len(path) and 1 < len(path) < len(ring)
    sectors = {frozenset((vertex, a, b)) for a, b in zip(path, path[1:])}
    assert sum(frozenset(face) in sectors for face in faces) == len(path)-1
    changed = [tuple(new if v == vertex else v for v in face)
               if frozenset(face) in sectors else face for face in faces]
    for endpoint in (path[0], path[-1]):
        forward = any(face[i] == new and face[(i+1) % 3] == endpoint
                      for face in changed for i in range(3))
        changed.append((vertex, endpoint, new) if forward else (vertex, new, endpoint))
    after = model(changed)
    assert len(after['source']) == len(current['source'])+6
    return changed


def construct_source():
    base, core, pairs = five_ear_base()
    target_faces, ears = insert_ears(base, core, pairs)
    target = model(target_faces)
    ring = target['rings'][core]
    faces, cluster = list(target_faces), {core}
    for i, ear in enumerate(sorted(ears)):
        start = ring.index(ear)
        path, j = [ear], (start+1) % len(ring)
        while ring[j] not in ears:
            path.append(ring[j])
            j = (j+1) % len(ring)
        path.append(ring[j])
        new = 5000+i
        faces = split_vertex(faces, core, path, new)
        cluster.add(new)
    for vertex, path, new in SPLITS:
        assert vertex in cluster
        faces = split_vertex(faces, vertex, path, new)
        cluster.add(new)
    return faces, cluster, target_faces, core, ears


def quotient_rotation(source, cluster):
    label = {d: -1 if v in cluster else v for d, v in source['source'].items()}
    keep = {d for d in label if label[d] != label[alpha(d)]}
    face = restrict(source['phi'], keep)
    rho = {d: face[alpha(d)] for d in keep}
    while True:
        digons = [f for f in cycles(face) if len(f) == 2]
        if not digons:
            break
        d = min(digons[0], key=repr)
        keep -= {d, alpha(d)}
        rho = restrict(rho, keep)
        face = {d: rho[alpha(d)] for d in keep}
    return rho, face, {d: label[d] for d in rho}


def replay():
    guards = verify_control(five_ear_base)
    guards.pop('original_five_six_source_reachability_established')
    guards.pop('original_five_six_source_reachability_refuted')
    faces, cluster, target_faces, core, ears = construct_source()
    target = model(target_faces)

    source = model(faces)
    G, R = source['graph'], target['graph']
    assert all(G.degree(v) in (5, 6) for v in G)
    assert sum(G.degree(v) == 5 for v in G) == 12
    assert len(G) == 56 and len(cluster) == 12 and len(R) == 45
    assert nx.is_connected(G.subgraph(cluster))
    assert nx.is_connected(G.subgraph(set(G)-cluster))
    project = lambda v: core if v in cluster else v
    assert {project(v) for v in G} == set(R)
    image_edges = {frozenset((project(a), project(b))) for a, b in G.edges
                   if project(a) != project(b)}
    assert image_edges == {frozenset(edge) for edge in R.edges}
    projected = [tuple(project(v) for v in face) for face in faces]
    projected = [face for face in projected if len(set(face)) == 3]
    assert len(projected) == len(target_faces)
    assert {oriented(face) for face in projected} == {
        oriented(face) for face in target_faces}
    # The surviving oriented triangles recover the literal target rotation.
    recovered = model(projected)
    for v in R:
        a, b = recovered['rings'][v], target['rings'][v]
        assert len(a) == len(b)
        assert any(a == b[i:]+b[:i] for i in range(len(b)))
    assert all(v in G and project(v) == v for v in R if v != core)
    assert all(G.degree(v) == 5 or R.degree(v) <= 3
               for v in R if v != core and R.degree(v) % 2)
    assert {v for v in R if v != core and R.degree(v) == 3} == ears
    assert all(G.degree(v) == 6 for v in ears)
    assert len(source['source']) == 324 and len(target['source']) == 258

    enlarged = cluster | ears
    pure = [set(face) <= enlarged for face in faces]
    boundary = {v for v in enlarged
                if any(v in face and yes for face, yes in zip(faces, pure))
                and any(v in face and not yes for face, yes in zip(faces, pure))}
    assert len(boundary) == 10 and ears <= boundary
    assert Counter(G.degree(v) for v in boundary) == {5: 2, 6: 8}
    assert sum(G.degree(v) == 5 for v in enlarged) == 5
    assert G.subgraph(enlarged).number_of_edges()+13 == 3*len(enlarged)
    hinges = []
    for x in sorted(cluster):
        outside = set(G[x])-enlarged
        selected = set(G[x]) & ears
        old = set(G[x]) & cluster
        if len(outside) == 3:
            assert G.degree(x) == 6 and len(selected) == 2 and len(old) == 1
            assert nx.is_connected(G.subgraph(cluster-{x}))
            assert all(G.degree(v) == 6 for v in selected)
            hinges.append(dict(vertex=x, ear_neighbours=sorted(selected),
                               ear_original_degrees=[G.degree(v) for v in sorted(selected)],
                               unique_core_neighbour=next(iter(old))))
    assert len(hinges) == 1 and hinges[0]['vertex'] == 5000
    # Test the actual predecessor that would create this particular leaf.
    # The source quotient fixes all exterior representatives uniquely.
    before_core = cluster-{5000, 6000}
    assert nx.is_connected(G.subgraph(before_core))
    rho, face, label = quotient_rotation(source, before_core)
    _, adjacent, degree, _ = stats(rho, face, label.__getitem__)
    assert degree[6000] == 4 and degree[5000] == 6
    violations = sorted(v for v, n in degree.items()
                        if v != -1 and n % 2 and n > 3 and G.degree(v) != 5)
    assert violations == [1000, 1004]
    assert all(degree[v] == 5 and G.degree(v) == 6 for v in violations)
    point = min((d for d in rho if label[d] == 6000 and label[alpha(d)] == -1), key=repr)
    folded, faces_after, labels_after, opposite = four_fold(rho, face, label, point, adjacent)
    _, graph_after, _, _ = stats(folded, faces_after, labels_after.__getitem__)
    assert opposite == 5000
    rename = lambda v: -1 if v == core else v
    assert graph_after == {frozenset((rename(a), rename(b))) for a, b in R.edges}
    digest = hashlib.sha256(json.dumps(sorted(oriented(list(f)) for f in faces)).encode()).hexdigest()
    return {
        'status': 'program_checked_original_source_hinge_control',
        'source_vertices': len(G), 'source_darts': len(source['source']),
        'source_degree_counts': dict(sorted(Counter(dict(G.degree()).values()).items())),
        'native_vertices': len(R), 'native_darts': len(target['source']),
        'source_core_vertices': len(cluster), 'source_core_pentagons': 5,
        'native_core_degree': R.degree(core), 'native_ears': len(ears),
        'native_odd_outside': sum(R.degree(v) % 2 for v in R if v != core),
        'actual_simple_spherical_rotations': True,
        'source_quotient_graph_exact': True, 'source_quotient_cyclic_order_exact': True,
        'connected_single_core_and_singleton_exterior_fibres': True,
        'injective_original_labels_and_low_odd_ancestry': True,
        'actual_original_five_six_source_supplied': True,
        'native_guards': guards, 'original_ear_degrees': [6]*len(ears),
        'enlarged_region_vertices': len(enlarged), 'enlarged_boundary_vertices': len(boundary),
        'boundary_original_degrees': sorted(G.degree(v) for v in boundary), 'hinges': hinges,
        'source_faces_sha256': digest, 'Lean_fixture': False,
        'initial_geometric_wheel_history_supplied': False,
        'literal_leaf_birth_predecessor': {
            'source_core_vertices': len(before_core), 'native_vertices': len(degree),
            'native_fold_hub': 6000, 'native_fold_hub_degree': degree[6000],
            'opposite_vertex': 5000, 'legal_four_fold_recovers_exact_native_child': True,
            'low_odd_ancestry_violations': violations,
            'their_original_degrees': [G.degree(v) for v in violations],
            'their_predecessor_native_degrees': [degree[v] for v in violations],
            'scope': 'This particular source-interpreted ordinary predecessor fails '
                'admission before its fold. A different earlier history is not ruled out.',
        },
        'failed_implications': [
            'The five-ear native control has no actual five/six source interpretation '
            'with connected core of size at least seven and low-odd ancestry.',
            'Those source and native degree/separation guards supply two original '
            'pentagons at a three-exterior-contact source hinge.'],
        'scope': 'One exact source control. Its twelve-vertex core does not contain a '
            'thirteen-vertex initial geometric wheel cluster. Reachability from that initial '
            'wheel and a compound repair using hexagonal ears remain open. No colouring '
            'statement, full source induction or impossibility of another repair is refuted.',
    }


def replay_leaf_birth():
    """One legal fold from the preserved original six-wheel prefix."""
    vertices, faces = capped_cylinder(6, 18)
    old_hub = 2+8*6
    rename = lambda v: old_hub if v == 0 else 0 if v == old_hub else v
    source = native(vertices, [tuple(rename(v) for v in face) for face in faces])
    G = source['graph']
    rho, face, label, cluster = initial(source)
    _, adjacent, degree, _ = stats(rho, face, label.__getitem__)
    assert len(cluster) == 13
    assert all(G.degree(v) == 6 for v in cluster)
    assert all(G.subgraph(cluster).degree(v) >= 2 for v in cluster)
    assert degree[38] == 4 and degree[32] == 6
    point = min((d for d in rho if label[d] == 38 and label[alpha(d)] == -1), key=repr)
    old_darts = len(rho)
    old_odd = sum(n % 2 for v, n in degree.items() if v != -1)
    rho, face, label, opposite = four_fold(rho, face, label, point, adjacent)
    assert opposite == 32
    cluster.update((38, 32))
    _, graph, degree, _ = stats(rho, face, label.__getitem__)
    assert len(rho)+12 == old_darts
    assert len(cluster) == 15 and nx.is_connected(G.subgraph(cluster))
    leaves = [v for v in sorted(cluster) if G.subgraph(cluster).degree(v) == 1]
    assert leaves == [32] and set(G[32]) & cluster == {38}
    project = lambda v: -1 if v in cluster else v
    observed = {frozenset((project(a), project(b))) for a, b in G.edges
                if project(a) != project(b)}
    assert observed == graph
    new_odd = sum(n % 2 for v, n in degree.items() if v != -1)
    assert old_odd == new_odd == 12
    return {
        'source_vertices': len(G), 'initial_source_core_vertices': 13,
        'after_fold_source_core_vertices': len(cluster),
        'initial_core_has_no_leaf': True, 'legal_four_fold_hub': 38,
        'opposite_original_vertex': opposite, 'new_core_leaf': 32,
        'its_unique_original_core_neighbour': 38,
        'source_degree_of_parent_and_leaf': [G.degree(38), G.degree(32)],
        'original_source_quotient_exact': True, 'original_six_wheel_prefix_supplied': True,
        'native_odd_before_and_after': [old_odd, new_odd],
        'native_darts_before_and_after': [old_darts, len(rho)],
        'final_saturated_residual_claimed': False,
        'failed_implication': 'A legal core four-fold preserves leaflessness of '
            'the induced contracted original-source region.',
        'scope': 'One actual source-derived legal prefix. This refutes plain '
            'leaflessness preservation, not a stronger invariant restricted to '
            'a final saturated state, or a compatible repair of the created leaf.',
    }


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    result = replay()
    result['actual_initial_wheel_leaf_birth'] = replay_leaf_birth()
    text = json.dumps(result, indent=2)+'\n'
    if args.output:
        args.output.write_text(text)
    print(text, end='')
