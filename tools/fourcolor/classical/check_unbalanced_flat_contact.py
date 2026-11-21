#!/usr/bin/env python3
"""Replay a source-derived flat contact whose cap budgets are two and twelve.

The source is generated from the existing geometric descriptor. Eleven
literal legal four-folds absorb only original degree-six vertices. Both
actual shores contain original odd vertices, but their common tip becomes
odd on both caps. This refutes universal balanced-contact supply alone.
There is no colouring search or assertion that the source is uncolourable.
"""
import argparse
from collections import Counter, defaultdict
import hashlib
import json
from pathlib import Path

from check_boundary_release_core import sphere
from check_original_flat_contact import alpha, four_fold, restrict


MOVES = [(3752, 3795), (3751, 3750), (3794, 3836), (3837, 3998),
         (3878, 3918), (3877, 3876), (3917, 3956), (3997, 4040),
         (3916, 3915), (3955, 3993), (3994, 4038)]


def orbits(permutation):
    unseen, result = set(permutation), []
    for start in permutation:
        if start not in unseen:
            continue
        orbit, point = [], start
        while not orbit or point != start:
            assert point in unseen
            unseen.remove(point)
            orbit.append(point)
            point = permutation[point]
        result.append(orbit)
    assert not unseen
    return result


def initial(model):
    rim = model['rings'][0]
    assert len(rim) == 6
    hats = set()
    for i, a in enumerate(rim):
        b = rim[(i + 1) % 6]
        thirds = [next(v for v in t if v not in (a, b))
                  for t in model['triangles'] if a in t and b in t]
        assert len(thirds) == 2 and 0 in thirds
        hats.add(next(v for v in thirds if v != 0))
    cluster = {0, *rim, *hats}
    assert len(cluster) == 13
    label = {d: -1 if v in cluster else v for d, v in model['source'].items()}
    keep = {d for d in label if label[d] != label[alpha(d)]}
    face = restrict(model['phi'], keep)
    rho = {d: face[alpha(d)] for d in keep}
    while True:
        digons = [f for f in orbits(face) if len(f) == 2]
        if not digons:
            break
        d = min((d for f in digons for d in f), key=repr)
        keep -= {d, alpha(d)}
        rho = restrict(rho, keep)
        face = {d: rho[alpha(d)] for d in keep}
    return rho, face, {d: label[d] for d in keep}, cluster


def validate(rho, face, label):
    darts = set(rho)
    assert darts == set(face) == set(rho.values()) == set(face.values())
    assert all(alpha(d) in darts and label[d] != label[alpha(d)] for d in darts)
    assert all(rho[alpha(d)] == face[d] and label[rho[d]] == label[d] for d in darts)
    nodes, faces = orbits(rho), orbits(face)
    degree = Counter(label.values())
    assert len(nodes) == len(degree)
    assert all(len({label[d] for d in node}) == 1 for node in nodes)
    assert all(len(f) == 3 for f in faces)
    assert len(degree) - len(darts) // 2 + len(faces) == 2
    edges = {frozenset((label[d], label[alpha(d)])) for d in darts}
    neighbours = defaultdict(set)
    for d in darts:
        neighbours[label[d]].add(label[alpha(d)])
    seen, todo = set(), [-1]
    while todo:
        v = todo.pop()
        if v not in seen:
            seen.add(v)
            todo.extend(neighbours[v] - seen)
    assert seen == set(degree)
    assert all(n <= 6 for v, n in degree.items() if v != -1)
    assert all(n >= 5 for v, n in degree.items()
               if v != -1 and frozenset((v, -1)) not in edges)
    return faces, degree, edges


def caps(rho, face, label, tip):
    faces, degree, _ = validate(rho, face, label)
    point = min((d for d in rho if label[d] == tip and label[alpha(d)] == -1), key=repr)
    star, d = [], point
    while d not in star:
        star.append(d)
        d = rho[d]
    other = [d for d in star if d != point and label[alpha(d)] == -1]
    assert len(other) == 1
    cut = {point[0], other[0][0]}
    assert len(cut) == 2
    face_of = {d: i for i, f in enumerate(faces) for d in f}
    neighbours = defaultdict(set)
    for d in rho:
        if d[0] not in cut:
            neighbours[face_of[d]].add(face_of[alpha(d)])
    selected, todo = set(), [face_of[point]]
    while todo:
        f = todo.pop()
        if f not in selected:
            selected.add(f)
            todo.extend(neighbours[f] - selected)
    assert selected and len(selected) < len(faces)
    assert all((d[0] in cut) == ((face_of[d] in selected)
                               != (face_of[alpha(d)] in selected)) for d in rho)
    result = []
    for side in [selected, set(range(len(faces))) - selected]:
        keep = {d for d in rho if face_of[d] in side or face_of[alpha(d)] in side}
        shore = {label[d] for d in keep}
        original_odd = sorted(v for v in shore if v not in (-1, tip) and degree[v] % 2)
        tip_triangles = sum(label[d] == tip and face_of[d] in side for d in rho)
        turn = restrict(rho, keep)
        phi = {d: turn[alpha(d)] for d in keep}
        while True:
            digons = [f for f in orbits(phi) if len(f) == 2]
            if not digons:
                break
            d = min((d for f in digons for d in f), key=repr)
            keep -= {d, alpha(d)}
            turn = restrict(turn, keep)
            phi = {d: turn[alpha(d)] for d in keep}
        values = {d: label[d] for d in keep}
        _, child_degree, _ = validate(turn, phi, values)
        odd = sum(n % 2 for v, n in child_degree.items() if v != -1)
        assert child_degree[tip] == tip_triangles == 3
        assert odd == len(original_odd) + 1
        assert min(child_degree.values()) >= 3
        assert len(turn) < len(rho)
        result.append(dict(vertices=len(child_degree), darts=len(turn),
                           core_degree=child_degree[-1], tip_degree=child_degree[tip],
                           source_odd_interior=original_odd, odd_outside=odd,
                           native_frame=True, strict_actual_darts=True))
    return sorted(result, key=lambda r: r['vertices'])


def verify():
    directory = Path(__file__).resolve().parent
    descriptor = (directory / 'boundary-release-core-witness.json').read_bytes()
    model = sphere(json.loads(descriptor))
    graph = model['graph']
    assert len(graph) == 4539
    assert Counter(dict(graph.degree()).values()) == Counter({5: 12, 6: 4527})
    rho, face, label, cluster = initial(model)
    assert len(cluster) == 13
    trace = []
    for step in range(len(MOVES) + 1):
        _, degree, edges = validate(rho, face, label)
        assert sum(n % 2 for v, n in degree.items() if v != -1) == 12
        assert all(graph.degree(v) == 6 for v in cluster)
        assert all(label[d] == (-1 if model['source'][d] in cluster
                                else model['source'][d]) for d in rho)
        trace.append(dict(step=step, vertices=len(degree), darts=len(rho),
                          core_degree=degree[-1], flat_absorbed_vertices=len(cluster)))
        if step == len(MOVES):
            break
        vertex, opposite = MOVES[step]
        point = min((d for d in rho if label[d] == vertex
                     and label[alpha(d)] == -1), key=repr)
        assert degree[vertex] == 4 and graph.degree(opposite) == 6
        before = len(rho)
        rho, face, label, actual = four_fold(rho, face, label, point, edges)
        assert actual == opposite and before - len(rho) == 12
        cluster.update((vertex, opposite))
    assert len(cluster) == 35 and degree[-1] == 40
    children = caps(rho, face, label, 4039)
    assert [(c['vertices'], c['darts'], c['odd_outside']) for c in children] == [
        (5, 18, 2), (4502, 27000, 12)]
    assert children[0]['source_odd_interior'] == [3957]
    assert set(children[0]['source_odd_interior']).isdisjoint(children[1]['source_odd_interior'])
    assert len(children[1]['source_odd_interior']) == 11
    assert sum(c['odd_outside'] for c in children) == 14
    return dict(status='program_checked_source_derived_unbalanced_contact',
                source_vertices=len(graph), source_degrees={'5': 12, '6': 4527},
                descriptor_sha256=hashlib.sha256(descriptor).hexdigest(),
                source_face_sha256=hashlib.sha256(json.dumps(model['triangles']).encode()).hexdigest(),
                moves=MOVES, trace=trace, cap_tip=4039, cap_tip_source_degree=6,
                caps=children,
                failed_implication='A saturated original-source flat absorption history '
                    'with a nontrivial parallel contact supplies two caps of odd budget at most6.',
                small_cap_uniform_Lean_consumer='FourColor.NativeSixOdd.colourable',
                larger_cap_odd_budget=12,
                source_geometry_Lean_proved=False, colouring_search_used=False,
                scope='The actual source and its legal flat history are replayed. Both '
                    'shore interiors contain odd vertices; a new odd seam tip occurs on '
                    'both caps. This refutes universal balanced-contact supply, not '
                    'colourability, another move schedule or the compositional programme.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    result = verify()
    if args.output:
        args.output.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
