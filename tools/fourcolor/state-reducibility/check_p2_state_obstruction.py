#!/usr/bin/env python3
"""Actual exterior ribbon states that cannot be filled by P2 or P3 patches.

Reuses one previously committed native 58/62-vertex fixture. No exterior or
colouring-class census is run. Every target twist mask is rejected by a literal
topological bridge or a five-clique in its actual face-adjacency graph. This
refutes fixed-outside state extension for the specified smaller reducers,
including recolouring that leaves the outside ribbon state fixed.
It does not refute weak P2 or every other possible reducer.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
from itertools import combinations
import json
from pathlib import Path
import shutil
import subprocess

from ribbon import face_components, validate_patch

HERE = Path(__file__).resolve().parent
FIXTURE = HERE.parent / 'classical/l0-source-parity-return-input.json'


def edge(a, b):
    return tuple(sorted((a, b)))


def plane_faces(rotation):
    vertices = set(rotation)
    assert all(len(ns) == len(set(ns)) == 3 for ns in rotation.values())
    assert all(v in rotation[w] for v, ns in rotation.items() for w in ns)
    reached, queue = {min(vertices)}, [min(vertices)]
    for v in queue:
        for w in rotation[v]:
            if w not in reached:
                reached.add(w)
                queue.append(w)
    assert reached == vertices
    seen, faces = set(), []
    for start in sorted((v, w) for v, ns in rotation.items() for w in ns):
        if start in seen:
            continue
        dart, walk = start, []
        while dart not in seen:
            seen.add(dart)
            walk.append(dart)
            v, w = dart
            ns = rotation[w]
            dart = w, ns[(ns.index(v)+1) % 3]
        assert dart == start
        faces.append(tuple(walk))
    assert len(vertices) - len(seen)//2 + len(faces) == 2
    return faces


def proper(rotation, field):
    return (set(field) == {edge(v, w) for v, ns in rotation.items() for w in ns}
            and all({field[edge(v, w)] for w in ns} == {1, 2, 3}
                    for v, ns in rotation.items()))


def source_field(raw, rotation):
    colours = raw['initial_field'].copy()
    first = raw['return_history'][0]
    for i in first['chain']:
        colours[i] = sum(first['pair']) - colours[i]
    field = dict(zip(map(tuple, raw['exterior_edges']), colours))
    path, ports = raw['path'], raw['ports']
    at = {v: [] for v in path}
    for (v, _), colour in zip(ports, colours[-6:]):
        at[v].append(colour)
    previous = at[path[0]][0] ^ at[path[0]][1]
    field[edge(path[0], path[1])] = previous
    for i, v in enumerate(path[1:-1], 1):
        following = previous ^ at[v][0]
        field[edge(v, path[i+1])] = following
        previous = following
    assert proper(rotation, field)
    return field


def ordered_ports(rotation, core):
    """Read the one boundary face of the actual embedded patch."""
    ports = sorted((v, w) for v in core for w in rotation[v] if w not in core)
    assert len(ports) == 6
    leaves = {(v, w): -1-i for i, (v, w) in enumerate(ports)}
    patch = {v: [w if w in core else leaves[v, w] for w in rotation[v]]
             for v in core}
    patch.update({leaves[v, w]: [v] for v, w in ports})
    seen, boundary = set(), []
    for start in ((v, w) for v, ns in patch.items() for w in ns):
        if start in seen:
            continue
        dart, endpoints = start, []
        while dart not in seen:
            seen.add(dart)
            v, w = dart
            if v < 0:
                endpoints.append(-1-v)
            ns = patch[w]
            dart = w, ns[(ns.index(v)+1) % len(ns)]
        if endpoints:
            boundary.append(endpoints)
    assert len(boundary) == 1 and len(boundary[0]) == 6
    return [ports[i] for i in boundary[0]]


def derive(configuration='P2'):
    raw = json.loads(FIXTURE.read_text())
    small = {int(v): ns for v, ns in raw['smaller_rotation'].items()}
    large = {int(v): ns for v, ns in raw['larger_rotation'].items()}
    source_faces, original_faces = plane_faces(small), plane_faces(large)
    assert len(small) == 58 and len(large) == 62
    assert min(map(len, original_faces)) == 5
    path, original_ports = raw['path'], raw['ports']
    old_exterior = set(small) - set(path)
    old_core = sorted(set(large) - old_exterior)
    positions = (0, 2, 3, 4, 6, 7)
    assert len(old_core) == 8 and old_exterior <= set(large)
    assert {edge(a, b) for a in old_core for b in large[a] if b in old_core} == {
        edge(old_core[i], old_core[(i+1) % 8]) for i in range(8)} | {edge(old_core[1], old_core[5])}
    if configuration == 'P2':
        core, source_core = old_core, set(path)
        large_ports = [(core[positions[p]], w) for p, (_, w) in enumerate(original_ports)]
        ports = list(original_ports)
        expected_lengths, reducer_name = [5, 5], 'four-vertex zigzag path'
    else:
        assert configuration == 'P3'
        around = [f for f in original_faces if any(v == old_core[1] for v, _ in f)]
        assert len(around) == 3 and all(len(f) == 5 for f in around)
        core = sorted({v for f in around for v, _ in f})
        assert len(core) == 10 and set(old_core) <= set(core)
        source_core = set(path) | (set(core) - set(old_core))
        large_ports = ordered_ports(large, set(core))
        ports = []
        for v, w in large_ports:
            if v in old_core:
                v = next(x for p, (x, y) in enumerate(original_ports)
                         if y == w and old_core[positions[p]] == v)
            ports.append((v, w))
        assert len(source_core) == 6
        assert sorted(sum(w in source_core for w in small[v])
                      for v in source_core) == [1, 2, 2, 2, 2, 3]
        source_inner_faces = [f for f in source_faces
                              if all(a in source_core and b in source_core
                                     for a, b in f)]
        assert list(map(len, source_inner_faces)) == [5]
        expected_lengths, reducer_name = [5, 5, 5], 'pentagonal cycle with one attached leaf'
    exterior = set(small) - source_core
    for (old, outside), (new, same_outside) in zip(ports, large_ports):
        assert outside == same_outside and outside in small[old] and outside in large[new]
        assert [w for w in small[outside] if w in exterior] == [
            w for w in large[outside] if w in exterior]
    assert sorted(len(f) for f in original_faces if all(a in core and b in core
                                                     for a, b in f)) == expected_lengths

    field = source_field(raw, small)
    vertex_index = {v: i for i, v in enumerate(sorted(small))}

    def sides(v, w):
        s = small[v].index(w)
        return 1 + 3*vertex_index[v] + s, 1 + 3*vertex_index[v] + (s-1) % 3

    labels = [None] * (3*len(small)+1)
    for v, ns in small.items():
        for s in range(3):
            labels[1+3*vertex_index[v]+s] = field[edge(v, ns[(s+2) % 3])] - 1
    parent = list(range(len(labels)))

    def root(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a

    def join(a, b):
        a, b = root(a), root(b)
        if a != b:
            parent[b] = a

    ribbons, outside_ribbons = [], []
    for u, v in sorted(field):
        a, b = sides(u, v)
        c, d = sides(v, u)
        bit = 0 if labels[a] == labels[d] else 1
        assert labels[a] != labels[b]
        assert ((labels[a], labels[b]) == ((labels[d], labels[c]) if bit == 0
                                         else (labels[c], labels[d])))
        ribbons.append((a, b, c, d, bit))
        if u in exterior and v in exterior:
            outside_ribbons.append((a, b, c, d, bit))
            for x, y in (((a, d), (b, c)) if bit == 0 else ((a, c), (b, d))):
                join(x, y)
    active = {1+3*vertex_index[v]+s for v in exterior for s in range(3)}
    boundary = []
    for old, outside in ports:
        after, before = sides(outside, old)
        boundary.extend((after, before))
    groups = {r: [] for r in {root(a) for a in active}}
    for a in active:
        groups[root(a)].append(a)
    assert all(len({labels[a] for a in group}) == 1 for group in groups.values())
    arc_groups = sorted((tuple(p for p, label in enumerate(boundary) if root(label) == r), r)
                        for r in groups if any(root(label) == r for label in boundary))
    assert len(arc_groups) == 6 and all(len(ends) == 2 for ends, _ in arc_groups)
    closed = sorted(set(groups) - {r for _, r in arc_groups})
    region_id = {r: i for i, (_, r) in enumerate(arc_groups)}
    region_id.update({r: 6+i for i, r in enumerate(closed)})
    arcs = tuple(ends for ends, _ in arc_groups)
    outside_adjacency = sorted({edge(region_id[root(a)], region_id[root(b)])
                                for a, b, _, _, _ in outside_ribbons})
    initial = [None] * len(region_id)
    for r, i in region_id.items():
        initial[i] = labels[groups[r][0]]
    assert all(initial[a] != initial[b] for a, b in outside_adjacency)

    # The full smaller state is a genuine proper three-face-coloured state.
    for a, b, c, d, bit in ribbons:
        for x, y in (((a, d), (b, c)) if bit == 0 else ((a, c), (b, d))):
            join(x, y)
    for group_root in {root(a) for a in range(1, len(labels))}:
        assert len({labels[a] for a in range(1, len(labels))
                    if root(a) == group_root}) == 1
    assert all(root(a) != root(b) for a, b, _, _, _ in ribbons)

    # Preserve the actual cyclic vertex readings of the larger embedded core.
    def core_sides(v, w):
        s = large[v].index(w)
        i = core.index(v)
        return 13+3*i+s, 13+3*i+(s-1) % 3

    target = []
    for p, (inside, outside) in enumerate(large_ports):
        after, before = core_sides(inside, outside)
        target.append((2*p+2, 2*p+1, before, after))
    for u in core:
        for v in large[u]:
            if v in core and u < v:
                a, b = core_sides(u, v)
                c, d = core_sides(v, u)
                target.append((a, b, c, d))
    expected_edges = 15 if configuration == 'P2' else 18
    assert validate_patch(target) == {'vertices': len(core), 'edges': expected_edges,
                                     'spokes': 6, 'state_space': 1 << expected_edges}
    return {
        'configuration': configuration, 'reducer': reducer_name,
        'source_reducer_vertices': len(source_core),
        'fixture_sha256': hashlib.sha256(FIXTURE.read_bytes()).hexdigest(),
        'smaller_vertices': len(small), 'larger_vertices': len(large),
        'original_minimum_face': min(map(len, original_faces)),
        'source_plane_faces': len(source_faces),
        'source_surface_faces': len({root(a) for a in range(1, len(labels))}),
        'source_state_mask_hex': hex(sum(bit << i for i, (*_, bit) in enumerate(ribbons))),
        'outside_state_mask_hex': hex(sum(bit << i for i, (*_, bit) in enumerate(outside_ribbons))),
        'arcs': arcs, 'outside_adjacency': outside_adjacency,
        'outside_three_colouring': initial, 'closed_outside_circles': len(closed),
        'target_ribbons': target,
    }


def classify(data):
    counts, cliques = Counter(), []
    arcs, target = data['arcs'], data['target_ribbons']
    state_count = 1 << len(target)
    first_closed = 1 + max(max(e) for e in target)
    for state in range(state_count):
        roots, adjacency = face_components(target, state, arcs)
        if any(a == b for a, b in adjacency):
            counts['internal_topological_bridge'] += 1
            continue
        regions = [roots[a+1] for a, _ in arcs]
        regions.extend(first_closed+i for i in range(data['closed_outside_circles']))
        full = adjacency | {edge(regions[a], regions[b])
                            for a, b in data['outside_adjacency']}
        if any(a == b for a, b in full):
            counts['outside_topological_bridge'] += 1
            continue
        vertices = sorted({a for pair in full for a in pair})
        clique = next((c for c in combinations(vertices, 5)
                       if all(edge(a, b) in full for a, b in combinations(c, 2))), None)
        assert clique is not None, ('Unclassified state', state)
        cliques.append({'state': state, 'clique': clique})
        counts['literal_K5'] += 1
    expected = ({'internal_topological_bridge': 32740,
                 'outside_topological_bridge': 20, 'literal_K5': 8}
                if data['configuration'] == 'P2' else
                {'internal_topological_bridge': 262007,
                 'outside_topological_bridge': 97, 'literal_K5': 40})
    assert dict(counts) == expected
    return {
        'schema': 1, 'evidence': 'ACTUAL_FIXED_EXTERIOR_STATE_OBSTRUCTION',
        **data, 'states_examined': state_count, 'classification': dict(counts),
        'K5_witnesses': cliques, 'all_exterior_four_colourings_excluded': True,
        'scope': 'Specified reducer and actual fixed outside ribbon state; no minimal-counterexample exclusion or exclusion of every other reducer.',
        'Lean_kernel_certificate': False,
    }


def c_input(data, *, remove_outside_constraints=False):
    adjacency = [] if remove_outside_constraints else data['outside_adjacency']
    nl = max(max(e) for e in data['target_ribbons'])
    rows = [[nl, len(data['target_ribbons']), 6, len(adjacency), -1], *data['target_ribbons'],
            *[list(arc)+[c] for arc, c in zip(data['arcs'], data['outside_three_colouring'])],
            *adjacency]
    return '\n'.join(' '.join(map(str, row)) for row in rows) + '\n'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--configuration', choices=['P2', 'P3'], default='P2')
    parser.add_argument('--check', type=Path)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--independent-c', type=Path,
                        help='Directory for compiling and running the separate exhaustive C verifier.')
    args = parser.parse_args()
    result = json.loads(json.dumps(classify(derive(args.configuration))))
    if args.check:
        assert result == json.loads(args.check.read_text())
    if args.independent_c:
        cc = shutil.which('cc')
        assert cc is not None
        args.independent_c.mkdir(parents=True, exist_ok=True)
        binary = args.independent_c / 'exhaustive_state_check'
        subprocess.run([cc, '-std=c11', '-O2', '-Wall', '-Wextra', '-Werror',
                        str(HERE / 'exhaustive_state_check.c'), '-o', str(binary)], check=True)
        for control in (False, True):
            text = c_input(result, remove_outside_constraints=control)
            run = subprocess.run([str(binary)], input=text, text=True,
                                 capture_output=True, check=True)
            checked = json.loads(run.stdout)
            assert checked['extension'] == control
            print(('C positive control: ' if control else 'C obstruction replay: ') + run.stdout.strip())
    if args.output:
        args.output.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({k: result[k] for k in ['evidence', 'states_examined',
                      'classification', 'all_exterior_four_colourings_excluded', 'scope']}, indent=2))


if __name__ == '__main__':
    main()
