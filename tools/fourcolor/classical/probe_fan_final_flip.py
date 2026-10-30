#!/usr/bin/env python3
"""Check the unfolded fan construction and the proposed local final flip.

Geometry uses literal planar disks. The local obstruction calculation uses
all balanced chromograms, following Gonthier/Werner and Emery, and checks
every matching response. It is not restricted to RSST-admitted configurations.
No physical exterior realizing the abstract closed obstruction is asserted.
Only one failed source field per context is saved, not colouring tables.
"""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path

from audit_capped_triangle_strip import from_faces, verify_rotations
from audit_strip_round_observers import decode
from bounded_fan_geometry import geometry, extend, colour_boundary
from probe_diamond_joint_repair import larger_system, check_closed
from probe_diamond_kempe import closure, apply_perm, PERMS


def edges(graph):
    return {tuple(sorted((a, b))) for a, ns in graph['adjacency'].items() for b in ns}


def flip(graph, p, s):
    faces, opposite = [], []
    for face in graph['faces'][:-1]:
        if p in face and s in face:
            assert len(face) == 3
            i = face.index(p)
            if face[(i+1) % 3] == s:
                opposite.insert(0, face[(i+2) % 3])
            else:
                opposite.append(face[(i+1) % 3])
        else:
            faces.append(face)
    assert len(opposite) == 2
    h, far = opposite
    assert far not in graph['adjacency'][h]
    faces += [[h, p, far], [h, far, s], graph['faces'][-1]]
    result = from_faces(faces, graph['ring'])
    assert edges(result) == (edges(graph)-{tuple(sorted((p, s)))}) | {tuple(sorted((h, far)))}
    return result, (h, far)


def subdisk(graph, core):
    core = set(core)
    faces = [f for f in graph['faces'][:-1] if core.intersection(f)]
    counts = Counter(tuple(sorted((a, b))) for f in faces for a, b in zip(f, f[1:]+f[:1]))
    boundary = {a: b for f in faces for a, b in zip(f, f[1:]+f[:1])
                if counts[tuple(sorted((a, b)))] == 1}
    ring = [min(boundary)]
    while boundary[ring[-1]] != ring[0]:
        ring.append(boundary[ring[-1]])
        assert len(ring) <= len(boundary)
    assert len(ring) == len(boundary)
    assert {v for f in faces for v in f} == set(ring) | core
    order = ring+sorted(core)
    labels = {v: i for i, v in enumerate(order)}
    result = from_faces([[labels[v] for v in f] for f in faces]+
                        [[labels[v] for v in ring[::-1]]], list(range(len(ring))))
    assert all(len(result['adjacency'][labels[v]]) == len(graph['adjacency'][v]) for v in core)
    return result, order


def rotation_faces(stars):
    remaining = {(v, w) for v, row in stars.items() for w in row}
    result = []
    while remaining:
        start = min(remaining)
        dart, face = start, []
        while True:
            assert dart in remaining
            remaining.remove(dart)
            v, w = dart
            face.append(v)
            row = stars[w]
            dart = w, row[(row.index(v)+1) % len(row)]
            if dart == start:
                break
        result.append(face)
    return result


def construction(d):
    target = geometry(d, 1)
    p, s = target['petals'][-3:-1]
    h, far, m = target['hub'], d-2, d-4
    source, diagonal = flip(target, p, s)
    assert diagonal == (h, far)
    leading = target['petals'][:-2]
    kept = set(source['adjacency'])-set(leading)
    initial = {e for e in edges(source) if set(e) <= kept}
    # The smaller source is also a literal minor of the target.
    image = lambda v: h if v == p else v
    contracted = {tuple(sorted((image(a), image(b)))) for a, b in edges(target)
                  if image(a) != image(b) and image(a) in kept and image(b) in kept}
    assert contracted-{tuple(sorted((h, far-1)))} == initial
    stars = {v: [w for w in source['stars'][v] if w in kept] for v in kept}
    faces = rotation_faces(stars)
    assert len(kept)-len(initial)+len(faces) == 2
    current = set(initial)
    frontier = [h]+list(range(2, far+1))
    for v in leading:
        assert all(tuple(sorted(e)) in current for e in zip(frontier[:3], frontier[1:4]))
        current.update(tuple(sorted((v, a))) for a in frontier[:4])
        frontier = [frontier[0], v]+frontier[3:]
    assert frontier == [h, p, far]
    assert current == edges(source)
    assert (current-{tuple(sorted((h, far)))}) | {tuple(sorted((p, s)))} == edges(target)
    assert len(kept) == m+9 and len(initial) == m+19
    assert len(target['adjacency']) == 2*m+8 and len(edges(target)) == 5*m+15
    assert 2*(len(edges(target))-len(initial)) == 8*(m-1) > 0
    return dict(hub=d, target_vertices=len(target['adjacency']), smaller_vertices=len(kept),
                smaller_darts=2*len(initial), target_darts=2*len(edges(target)),
                exact_minor=True, source_spherical_euler_balance=True,
                new_insertions=len(leading), initial_hole=[h]+list(range(2, far+1)),
                final_frontier=frontier, existing_cap_vertex=s,
                source_diagonal=[h, far], target_diagonal=[p, s], exact_adjacency=True)


def local_test(count):
    target = geometry(7, 1)
    p, s = target['petals'][-3:-1]
    source, _ = flip(target, p, s)
    local, order = subdisk(target, target['petals'][-count:])
    source_local, source_order = subdisk(source, target['petals'][-count:])
    assert order == source_order
    codes, _, words = decode(len(local['ring']))
    universe, grams = larger_system(len(local['ring']))
    good, source_fields = set(), {}
    for code, raw in zip(codes, words):
        word = tuple(map(int, raw))
        boundary = colour_boundary(local['ring'], word)
        if extend(local, boundary) is not None:
            good.update(apply_perm(word, p) for p in PERMS)
        field = extend(source_local, boundary)
        if field is not None:
            source_fields[int(code)] = word, field
    bad, levels, witnesses = closure(universe, grams, good)
    check_closed(universe, bad, witnesses, good)
    failed = [(code, word, field) for code, (word, field) in source_fields.items() if word in bad]
    assert failed
    code, word, field = failed[0]
    assert extend(local, colour_boundary(local['ring'], word)) is None
    return dict(petal_context=count, ring=len(local['ring']), target_vertices=len(order),
                target_extending_orbits=sum(tuple(map(int, w)) in good for w in words),
                terminal_bad_orbits=sum(tuple(map(int, w)) in bad for w in words),
                closure_sizes=levels, source_supported_bad_orbits=len(failed),
                terminal_sha256=sha256(json.dumps(sorted(bad)).encode()).hexdigest(),
                first_failure=dict(code=code, word=list(word),
                    source_whole_colouring=[field[v] for v in sorted(field)],
                    matching=witnesses[word]), native_vertex_order=order)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit('Run without optimization: assertions check the replay.')
    result = dict(status='PROGRAM_GEOMETRY_AND_ABSTRACT_LOCAL_FLIP_OBSTRUCTIONS',
                  geometry=[construction(d) for d in range(7, 12)],
                  local=[local_test(count) for count in (3, 4)],
                  scope='Exact native disk geometry and abstract closed obstructions only. '
                  'No physical trapped exterior, full fan refutation, or oracle is claimed. '
                  'The local disks are outside the RSST reader configuration conditions; '
                  'their closure uses the independent generic chromogram calculation.')
    text = json.dumps(result, indent=2)+'\n'
    if args.output:
        args.output.write_text(text)
    print(text, end='')


if __name__ == '__main__':
    main()
