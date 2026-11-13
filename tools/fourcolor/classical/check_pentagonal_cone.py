#!/usr/bin/env python3
"""Replay the conical formula on literal triangular sectors.

The universal field and ordered strip contract are Lean proofs. This
independent replay checks the sector identification, complete adjacency,
apex degree, disk topology, and all shared values without a search solver.
It does not supply conical charts in arbitrary spherical graphs.
"""
import argparse
from collections import defaultdict
from itertools import combinations
import json
from pathlib import Path
import re

import networkx as nx

from check_supplied_fan_geometry import refine


def check(radius):
    assert radius >= 6
    root = Path(__file__).resolve().parents[3]
    source = root / 'lean/fourcolor-classical/MettapediaFourColor/JunctionStripPatterns.lean'
    patterns = [tuple(map(int, w)) for w in re.findall(
        r'\| \d+ => "([0-3]{21})"', source.read_text())]
    assert len(patterns) == 13
    coarse = [(0, k+1, (k+1) % 5+1) for k in range(5)]
    vertices, faces, ids = refine(list(range(6)), coarse, radius)
    graph = nx.Graph()
    graph.add_nodes_from(vertices)
    graph.add_edges_from(edge for face in faces for edge in combinations(face, 2))

    def site(k, i, j):
        weights = {0: radius-i-j, k+1: i, (k+1) % 5+1: j}
        assert min(weights.values()) >= 0
        return ids[tuple(sorted((v, a) for v, a in weights.items() if a))]

    edges = set()
    for k in range(5):
        for i in range(radius):
            for j in range(radius-i):
                triangle = (site(k, i, j), site(k, i+1, j), site(k, i, j+1))
                edges.update(tuple(sorted(e)) for e in combinations(triangle, 2))
    assert edges == {tuple(sorted(e)) for e in graph.edges()}
    apex = site(0, 0, 0)
    assert set(graph[apex]) == {site(k, 1, 0) for k in range(5)}
    assert len(graph[apex]) == 5
    boundary = {site(k, i, radius-i) for k in range(5) for i in range(radius+1)}
    assert len(boundary) == 5*radius
    assert all(graph.degree(v) == 6 for v in vertices if v != apex and v not in boundary)
    assert len(vertices) == 1+5*radius*(radius+1)//2
    assert len(vertices)-len(edges)+len(faces) == 1

    incidence = defaultdict(list)
    for face in faces:
        for a, b in zip(face, face[1:]+face[:1]):
            incidence[tuple(sorted((a, b)))].append((a, b))
    for edge, oriented in incidence.items():
        assert len(oriented) == (1 if set(edge) <= boundary else 2)
        if len(oriented) == 2:
            assert oriented[0] == oriented[1][::-1]

    def palette(a):
        return (0, 2, 1, 3)[a]

    def formula(state, k, i, j):
        word = patterns[state]
        if i == j == 0:
            return palette(word[3])
        if k == 0 and j <= 3:
            return palette(word[7*(i % 3)+j+3])
        if k == 4 and i <= 3:
            return palette(word[7*((i+j) % 3)+3-i])
        return ((i+2*j) if k % 2 == 0 else (2*i+j)) % 3

    rows = []
    for state in (1, 2):
        field = {}
        for k in range(5):
            for i in range(radius+1):
                for j in range(radius+1-i):
                    vertex, colour = site(k, i, j), formula(state, k, i, j)
                    assert vertex not in field or field[vertex] == colour
                    field[vertex] = colour
        assert len(field) == len(vertices)
        assert all(field[a] != field[b] for a, b in graph.edges())
        ports = 0
        for x in range(3, radius-2):
            for y in range(7):
                vertex = site(0, x, y-3) if y >= 3 else site(4, 3-y, x-(3-y))
                assert field[vertex] == palette(patterns[state][7*(x % 3)+y])
            ports += 1
        rows.append(dict(state=state, apex_colour=field[apex], checked_ports=ports,
                         checked_edges=len(edges), all_common_values_retained=True))
    return dict(status='solver-free literal replay passed', radius=radius,
                vertices=len(vertices), edges=len(edges), triangles=len(faces),
                apex_degree=5, nonboundary_other_degrees=6, complete_adjacency=True,
                fields=rows,
                scope='Actual conical disks and exact ordered strip fields; universal native chart supply remains open.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--radius', type=int, default=12)
    args = parser.parse_args()
    print(json.dumps(check(args.radius), indent=2))
