#!/usr/bin/env python3
"""Exact native polygon filling and two scoped supply obstructions.

No search solver is imported. The positive witness checks noncrossing
polygon fillings, actual spherical rotations, retained edge identities,
strict dart descent and complete colour reconstruction. Negative replays
exhaust geometric parity choices on fixed physical maps; they do not
refute off-forest or joint cross-path supply.
"""
import argparse
import json
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path

from check_supplied_fan_geometry import capped_antiprism, refine, native, old_edge, three_colour
from check_native_parity_routes import paths_and_frames


@lru_cache(None)
def triangulations(p):
    """All polygon triangulations, split at the triangle on the closing edge."""
    if len(p) == 2:
        return ((),)
    return tuple(((p[0], p[k], p[-1]),) + a + b
                 for k in range(1, len(p)-1)
                 for a in triangulations(p[:k+1])
                 for b in triangulations(p[k:]))


def masks(M, v):
    n = len(M['rings'][v])
    r = [M['rings'][v][-i % n] for i in range(n)]
    # In a triangulated polygon faceincidence = diagonaldegree + 1.
    # Both have the same parity as the degree change diagonaldegree - 1.
    # An odd centre is itself removed, and independence prevents other
    # selected holes from changing that centre's parity.
    return [sum(1 << r[i] for i in range(n) if sum(i in t for t in ts) % 2)
            ^ ((1 << v) if n % 2 else 0) for ts in triangulations(tuple(range(n)))]


def nine_hole_witness():
    receipt = json.loads(Path(__file__).with_name('polygonal-hole-witness.json').read_text())
    vs, fs, _ = refine(*capped_antiprism(5), 2)
    M = native(vs, fs)
    selected = {o['centre'] for o in receipt['choices']}
    assert len(selected) == len(receipt['choices']) == 9
    assert all(not M['graph'].has_edge(u, v) for u, v in combinations(selected, 2))
    faces = [t for t in fs if not selected.intersection(t)]
    meta = [None] * len(faces)
    histogram = Counter()
    for choice in receipt['choices']:
        v, ring, ts = choice['centre'], choice['ring'], choice['triangles']
        assert len(ring) == 6 and ring == [M['rings'][v][-i % 6] for i in range(6)]
        assert len(ts) == 4
        assert all(len(set(t)) == 3 and all(0 <= i < 6 for i in t) for t in ts)
        arcs = Counter((t[i], t[(i+1) % 3]) for t in ts for i in range(3))
        for a, b in list(arcs):
            expected = 1 if b == (a+1) % 6 else -1 if a == (b+1) % 6 else 0
            assert arcs[a, b] - arcs[b, a] == expected
        edges = {tuple(sorted(e)) for e in arcs}
        diagonals = [e for e in edges if (e[0]-e[1]) % 6 not in (1, 5)]
        assert len(diagonals) == 3
        for (a, b), (c, d) in combinations(diagonals, 2):
            if len({a, b, c, d}) == 4:
                assert not ((a < c < b) != (a < d < b))
        histogram[sum((sum(i in e for e in diagonals)+1) % 2 for i in range(6))] += 1
        for t in ts:
            faces.append(tuple(ring[i] for i in t))
            meta.append((v, ring))

    def edge_of(f, _i, a, b):
        if meta[f] is None:
            return old_edge(a, b)
        v, ring = meta[f]
        if (ring.index(a)-ring.index(b)) % 6 in (1, 5):
            return old_edge(a, b)
        return ('fill', v, min(a, b), max(a, b))

    N = native([v for v in vs if v not in selected], faces, edge_of)
    assert all(len(r) % 2 == 0 for r in N['rings'].values())
    assert len(M['source']) - len(N['source']) == 54
    assert all(old_edge(u, v) in N['edges'] for u, v in M['graph'].edges()
               if u not in selected and v not in selected)
    C = three_colour(N)
    C.update({v: 3 for v in selected})
    assert all(C[u] != C[v] for u, v in M['graph'].edges())
    return dict(input_vertices=42, output_vertices=33, selected_hexagons=9,
                dart_drop=54, native_sphere=True, complete_reconstruction=True,
                parity_support_histogram=dict(histogram), Lean_certificate=False)


def forest_only_obstruction():
    vs, fs, _ = refine(*capped_antiprism(5), 3)
    M = native(vs, fs)
    paths, _, optimum, _ = paths_and_frames(vs, fs)
    odd = sum(1 << v for v in vs if len(M['rings'][v]) % 2)
    options = {v: [0] + masks(M, v) for path in paths for v in path}
    touch = []
    for path in paths:
        touched = 0
        for v in path:
            for mask in options[v]:
                touched |= mask
        touch.append(touched)
    records = []
    for k, path in enumerate(paths):
        others = 0
        for j, mask in enumerate(touch):
            if j != k:
                others |= mask
        private = touch[k] & ~others
        legal = 0
        for choice in product(*(range(len(options[v])) for v in path)):
            selected = {v for v, i in zip(path, choice) if i}
            if any(M['graph'].has_edge(u, v) for u, v in combinations(selected, 2)):
                continue
            legal += 1
            support = 0
            for v, i in zip(path, choice):
                support ^= options[v][i]
            assert (support ^ odd) & private
        assert legal == 204
        records.append(dict(path=path, legal_assignments=legal, private_survivors=0))
    assert len(paths) == 6
    return dict(input_vertices=92, minimum_forest_edges=optimum, components=records,
                scope='This displayed minimum forest, centres only on its non-isolated vertices',
                other_forests_or_off_forest_centres='undecided', Lean_certificate=False)


def individual_path_obstruction():
    vs, fs, _ = refine(*capped_antiprism(5), 2)
    M = native(vs, fs)
    path = [0, 2, 4]
    assert all(M['graph'].has_edge(a, b) for a, b in zip(path, path[1:]))
    assert all(len(M['rings'][v]) == 5 for v in (path[0], path[-1]))
    allowed = sorted({w for v in path for w in [v, *M['graph'][v]]})
    assert len(allowed) == 11
    options = {v: set(masks(M, v)) for v in allowed}
    wanted = (1 << path[0]) | (1 << path[-1])
    selections, maximum = 0, 0
    for k in range(len(allowed)+1):
        for selected in combinations(allowed, k):
            if any(M['graph'].has_edge(a, b) for a, b in combinations(selected, 2)):
                continue
            selections += 1
            maximum = max(maximum, len(selected))
            reachable = {0}
            for v in selected:
                reachable = {a ^ b for a in reachable for b in options[v]}
            assert wanted not in reachable
    assert selections == 73
    return dict(input_vertices=42, path=path, eligible_centres=allowed,
                independent_selections=selections, maximum_selected=maximum,
                endpoint_only_transport=False, Lean_certificate=False,
                scope='All pentagonal/hexagonal fillings in this path closed neighbourhood; joint cross-path choices remain possible')


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    assert len(triangulations(tuple(range(5)))) == 5
    assert len(triangulations(tuple(range(6)))) == 14
    receipt = dict(nine_hole_witness=nine_hole_witness(),
                   forest_only_obstruction=forest_only_obstruction(),
                   individual_path_obstruction=individual_path_obstruction())
    text = json.dumps(receipt, indent=2) + '\n'
    if args.output:
        args.output.write_text(text)
    print(text, end='')


if __name__ == '__main__':
    main()
