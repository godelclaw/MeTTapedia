#!/usr/bin/env python3
"""Independent native replays of periodic hexagonal parity corridors.

Root choices come from a geometric formula. Every replay constructs the
quotient rotation, checks even degree and exact dart decrease, then recovers
one complete colouring. These finite supply checks are separate from the
uniform Lean transport theorem. No search solver is used.
"""
from itertools import combinations
from pathlib import Path
import argparse
import json

from check_supplied_fan_geometry import (
    capped_antiprism, capped_cylinder, intrinsic, native, refine, verify_roots,
)


def barycentric_key(*pairs):
    return tuple(sorted((v, w) for v, w in pairs if w))


def corridor(a, b, c, cells, ids):
    """The edge a--b in triangle abc, at refinement frequency 3*cells."""
    assert cells >= 1
    f = 3*cells
    roots = {}
    for j in range(cells):
        first = ids[barycentric_key((a, f-3*j-1), (b, 3*j), (c, 1))]
        first_root = ids[barycentric_key((a, f-3*j-1), (b, 3*j+1))]
        second = ids[barycentric_key((a, f-3*j-2), (b, 3*j+2))]
        second_root = ids[barycentric_key((a, f-3*j-3), (b, 3*j+2), (c, 1))]
        assert first not in roots and second not in roots and first != second
        roots.update({first: first_root, second: second_root})
    return roots


def replay_corridors(vertices, faces, frames, cells):
    new_vertices, new_faces, ids = refine(vertices, faces, 3*cells)
    sphere = native(new_vertices, new_faces)
    roots = {}
    for a, b, c in frames:
        assert any(set(t) == {a, b, c} for t in faces)
        local = corridor(a, b, c, cells, ids)
        assert not roots.keys() & local.keys()
        assert all(len(sphere['rings'][v]) == 6 for v in local)
        # Check each corridor's exact endpoint support separately.
        support = set()
        for v, root in local.items():
            ring = sphere['rings'][v]
            j = ring.index(root)
            support.symmetric_difference_update([ring[(j-1) % 6], ring[(j+1) % 6]])
        assert support == {ids[((a, 3*cells),)], ids[((b, 3*cells),)]}
        roots.update(local)
    replay = verify_roots(sphere, roots)
    assert replay['actual_darts_removed'] == 12*cells*len(frames)
    return {**intrinsic(sphere), **replay}


def antiprism_frames(n):
    a = lambda i: 2+i % n
    b = lambda i: 2+n+i % n
    if n % 2:
        return [(0, a(0), a(1)), (1, b(n-1), b(n-2))] + [
            (a(i+1), b(i), b(i+1)) for i in range(n-1)]
    return [(a(i), b(i), a(i+1)) for i in range(n)]


def cylinder_frames(n, height):
    assert n % 2 == 0
    a = lambda i: 2+i % n
    b = lambda i: 2+n*(height-1)+i % n
    return [(a(i), a(i+1), 0) for i in range(0, n, 2)] + [
        (b(i), b(i+1), 1) for i in range(0, n, 2)]


def capacity_obstruction():
    original_vertices, original_faces = capped_antiprism(5)
    vertices, faces, ids = refine(original_vertices, original_faces, 2)
    sphere = native(vertices, faces)
    odd = {v for v in vertices if len(sphere['rings'][v]) == 5}
    centres = {v: tuple(a for a, _ in key) for key, v in ids.items() if len(key) == 2}
    assert len(odd) == 12 and len(centres) == 30
    assert all(sum(u in odd for u in (r[(j-1) % 6], r[(j+1) % 6])) <= 1
               for r in sphere['rings'].values() if len(r) == 6 for j in range(6))
    incidences = {v: {i for i, f in enumerate(original_faces) if set(e) <= set(f)}
                  for v, e in centres.items()}
    assert all(len(s) == 2 for s in incidences.values())
    for a, b in combinations(centres, 2):
        assert sphere['graph'].has_edge(a, b) == bool(incidences[a] & incidences[b])
    # Independent centres occupy disjoint pairs among 20 coarse triangles:
    # there can be at most 10, but each of 12 odd vertices needs a flip.
    assert len(original_faces)//2 < len(odd)
    roots = {0: 1, 4: 2, 5: 1, 11: 12, 14: 22, 15: 16,
             21: 13, 26: 20, 27: 37, 33: 28, 36: 34, 41: 40}
    return {**intrinsic(sphere), 'hexagonal_only_supply': False,
            'required_hexagonal_holes': 12, 'independent_hexagonal_capacity': 10,
            'mixed_repair': verify_roots(sphere, roots)}


def replay():
    results = []
    for n, k in [(5, 1), (5, 3), (6, 2), (7, 1), (7, 4), (10, 2)]:
        frames = antiprism_frames(n)
        results.append({'family': 'refined-antiprism', 'rim': n, 'frequency': 3*k,
                        'corridors': len(frames),
                        **replay_corridors(*capped_antiprism(n), frames, k)})
    for n, h, k in [(6, 3, 1), (6, 5, 2), (8, 4, 1), (8, 3, 3), (10, 4, 2)]:
        frames = cylinder_frames(n, h)
        results.append({'family': 'refined-cylinder', 'width': n, 'height': h,
                        'frequency': 3*k, 'corridors': len(frames),
                        **replay_corridors(*capped_cylinder(n, h), frames, k)})
    return {'status': 'program-checked', 'family_supply': results,
            'hexagonal_capacity_obstruction': capacity_obstruction(),
            'universal_mixed_hole_supply': 'open'}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    payload = json.dumps(replay(), indent=2)+'\n'
    if args.output:
        args.output.write_text(payload)
    print(payload, end='')
