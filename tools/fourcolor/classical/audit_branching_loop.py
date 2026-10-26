#!/usr/bin/env python3
"""Replay one whole-circle sewing obstruction and its spherical repair.

The mesh and cyclic stars are reconstructed from integer coordinates.
The same input also identifies the actual two bichromatic loop components
of the nine-vertex-cap quotient. No colouring search or colour table is used.
"""

import argparse
from collections import Counter
from itertools import product
import json
from pathlib import Path

import networkx as nx

from audit_even_wheel_repair import geometry as wheel


def cross(a, b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])


def outward(face):
    a, b, c = face
    normal = cross(tuple(y-x for x, y in zip(a, b)), tuple(y-x for x, y in zip(a, c)))
    return face if sum(x*y for x, y in zip(normal, a)) > 0 else [a, c, b]


def mesh():
    faces = []
    for signs in product((-1, 1), repeat=3):
        def point(a, b):
            return (signs[0]*a, signs[1]*b, signs[2]*(9-a-b))
        for a in range(10):
            for b in range(10-a):
                if a+b < 9:
                    faces.append(outward([point(a, b), point(a+1, b), point(a, b+1)]))
                if a+b < 8:
                    faces.append(outward([point(a+1, b), point(a+1, b+1), point(a, b+1)]))
    coordinates = sorted({v for f in faces for v in f if max(map(abs, v)) <= 5})
    names = {v: i for i, v in enumerate(coordinates)}
    faces = [[names[v] for v in f] for f in faces if all(v in names for v in f)]
    directed = {(a, b) for f in faces for a, b in zip(f, f[1:]+f[:1])}
    rings = []
    for axis, sign in product(range(3), (-1, 1)):
        ring = []
        other = [i for i in range(3) if i != axis]
        for c in range(16):
            y, z = ((4-c, c) if c < 4 else (4-c, 8-c) if c < 8 else
                    (c-12, 8-c) if c < 12 else (c-12, c-16))
            v = [0, 0, 0]
            v[axis], v[other[0]], v[other[1]] = sign*5, y, z
            ring.append(names[tuple(v)])
        if (ring[0], ring[1]) in directed:
            ring.reverse()
        assert all((b, a) in directed for a, b in zip(ring, ring[1:]+ring[:1]))
        rings.append(ring)
    assert len(coordinates) == 176
    return faces, coordinates, rings


def annulus(faces, left, right):
    assert len(left) == len(right) == 16
    for i in range(16):
        j = (i+1) % 16
        faces.extend([[left[j], left[i], right[i]], [left[j], right[i], right[j]]])


def fill_wheel(faces, ring, fresh):
    disk, *_ = wheel(8, [])
    move = lambda v: v+fresh
    faces.extend([[move(v) for v in f] for f in disk['faces'][:-1]])
    annulus(faces, [move(v) for v in disk['ring']], ring)
    return fresh+len(disk['adjacency'])


def check_closed(faces, expected_vertices, expected_euler):
    adjacency = {v: set() for f in faces for v in f}
    turns = {}
    darts = Counter()
    for f in faces:
        assert len(f) == len(set(f)) == 3
        for a, v, b in zip(f[-1:]+f[:-1], f, f[1:]+f[:1]):
            assert (v, b) not in turns
            turns[v, b] = a
            darts[v, b] += 1
            adjacency[v].update((a, b))
    assert set(darts.values()) == {1}
    assert all((v, u) in darts for u, v in darts)
    for v, ns in adjacency.items():
        start = min(ns)
        seen = set()
        w = start
        while w not in seen:
            seen.add(w)
            w = turns[v, w]
        assert w == start and seen == ns
    graph = nx.Graph(adjacency)
    assert nx.is_connected(graph)
    vertices, edges, count_faces = len(adjacency), len(darts)//2, len(faces)
    assert vertices == expected_vertices
    assert vertices-edges+count_faces == expected_euler
    planar = nx.check_planarity(graph)[0]
    assert planar == (expected_euler == 2)
    return dict(vertices=vertices, edges=edges, faces=count_faces,
                euler=expected_euler, orientable_genus=(2-expected_euler)//2,
                connected=True, complete_cyclic_stars=True, all_faces_triangles=True,
                underlying_graph_planar=planar)


def sewing_probe():
    faces, coordinates, rings = mesh()
    fresh = len(coordinates)
    for p in range(2, 6):
        fresh = fill_wheel(faces, rings[p], fresh)
    row = list(range(fresh, fresh+16))
    annulus(faces, rings[0][::-1], row)
    annulus(faces, row, rings[1])
    torus = check_closed(faces, 292, 0)
    repaired, _, rings = mesh()
    fresh = len(coordinates)
    for ring in rings:
        fresh = fill_wheel(repaired, ring, fresh)
    sphere = check_closed(repaired, 326, 2)
    return dict(failed_operation='Sewing two whole mesh frontiers through an annulus',
                sewn=torus,
                repair='Keep the two frontiers separate and fill them with certified wheel disks',
                repaired=sphere,
                scope='This closed-circle sewing operation adds a handle; other loop decompositions remain available')


def components(adjacency, field, pair):
    unseen = {v for v in adjacency if field[v] in pair}
    result = []
    while unseen:
        root = min(unseen)
        unseen.remove(root)
        found, todo = {root}, [root]
        while todo:
            for v in adjacency[todo.pop()] & unseen:
                unseen.remove(v)
                found.add(v)
                todo.append(v)
        result.append(found)
    return result


def phase_probe():
    faces, coordinates, rings = mesh()
    adjacency = {i: set() for i in range(230)}
    for f in faces:
        for v, w in zip(f, f[1:]+f[:1]):
            adjacency[v].add(w)
            adjacency[w].add(v)
    field = {i: 2*(x % 2)+y % 2 for i, (x, y, _) in enumerate(coordinates)}
    for p, ring in enumerate(rings):
        pole = 176+9*p
        field[pole] = 0 if p < 4 else 1
        for j in range(8):
            free = pole+j+1
            field[free] = 1 if p < 2 else 2
            adjacency[free].add(pole)
            adjacency[pole].add(free)
        for c, v in enumerate(ring):
            for w in (pole, pole+c//2+1):
                adjacency[v].add(w)
                adjacency[w].add(v)
    assert all(field[v] != field[w] for v in adjacency for w in adjacency[v])
    bad = dict(field)
    bad[167] = 3-bad[167]
    assert 151 in adjacency[167] and bad[167] == bad[151]
    result = []
    for z in (-4, 4):
        found = components(adjacency, field, (1, 2))
        plane = {i for i, xyz in enumerate(coordinates) if xyz[2] == z}
        component = next(c for c in found if min(plane) in c)
        assert len(plane) == 20 and component & set(range(176)) == plane
        assert len(component) == 24
        for v in component:
            field[v] = 3-field[v]
        assert all(field[v] != field[w] for v in adjacency for w in adjacency[v])
        result.append(dict(height=z, core_cycle_vertices=sorted(plane),
                           attached_free_vertices=sorted(component-plane),
                           actual_component_size=len(component)))
    expected = {i: (3-(2*(x % 2)+y % 2) if abs(z) == 4 else 2*(x % 2)+y % 2)
                for i, (x, y, z) in enumerate(coordinates)}
    assert all(field[i] == value for i, value in expected.items())
    return dict(quotient_vertices=230, colour_pair=[1, 2], components=result,
                disjoint=True, switched_field_proper=True, current_components_recomputed=True,
                shared_endpoint=[167, 151],
                scope='Exact physical component and formula checks; Lean proves the joint phase and reconstruction laws')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit('Assertions are required.')
    report = dict(sewing=sewing_probe(), phases=phase_probe())
    text = json.dumps(report, indent=2)+'\n'
    if args.output:
        args.output.write_text(text)
    print(text, end='')


if __name__ == '__main__':
    main()
