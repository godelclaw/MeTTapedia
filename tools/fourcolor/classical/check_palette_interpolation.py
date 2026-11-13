#!/usr/bin/env python3
"""Construct two shared palette repairs using graph distance and six swap words.

Both inputs are literal induced triangular-grid patches. The source
three-colouring, separator components and four-edge boundary margins are
constructed directly. No search solver or graph-colouring table is used.
These are flat-patch consumers, not universal spherical-core suppliers.
"""
from itertools import permutations
import json

import networkx as nx

MOVES = [[], [1, 2, 1], [0, 1, 0], [0, 1, 2, 0], [0, 2, 1, 0], [0, 2, 0]]
PALETTES = list(permutations(range(3)))
DIRECTIONS = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]


def path(phase, stage):
    palette = list(PALETTES[phase]) + [3]
    for hue in MOVES[phase][:stage]:
        palette[hue], palette[3] = palette[3], palette[hue]
    return palette


def patch(kind):
    bound = 12 if kind == 'elbow' else 16
    graph = nx.Graph()
    graph.add_nodes_from((x, y) for x in range(-bound, bound+1)
                         for y in range(-bound, bound+1))
    graph.add_edges_from((v, (v[0]+dx, v[1]+dy)) for v in graph
                         for dx, dy in DIRECTIONS if (v[0]+dx, v[1]+dy) in graph)
    if kind == 'elbow':
        separator = {(x, 0) for x in range(-bound, 1)} | {(0, y) for y in range(bound+1)}
    else:
        separator = {(x, y) for x in range(-8, 9) for y in range(-8, 9)
                     if abs(x) == 8 or abs(y) == 8}
        separator |= {(x, 0) for x in range(8, bound+1)}
        separator |= {(x, 0) for x in range(-bound, -7)}
        separator |= {(0, y) for y in range(8, bound+1)}
    assert nx.is_connected(graph.subgraph(separator))
    return graph, separator


def check(kind):
    graph, separator = patch(kind)
    hue = {v: (v[0]+2*v[1]) % 3 for v in graph}
    assert all(hue[a] != hue[b] for a, b in graph.edges())
    margin = nx.multi_source_dijkstra_path_length(graph, separator, weight=None)
    components = sorted(nx.connected_components(graph.subgraph(set(graph)-separator)), key=min)
    domains = [{v for v in part if margin[v] >= 4} for part in components]
    domains = [domain for domain in domains if domain]
    assert len(domains) == (2 if kind == 'elbow' else 4)
    phases = [1, 3] if kind == 'elbow' else [0, 3, 4, 5]
    distances = [nx.multi_source_dijkstra_path_length(graph, domain, weight=None) for domain in domains]
    minimum = min(distances[i][v] for i in range(len(domains))
                  for j in range(len(domains)) if i != j for v in domains[j])
    assert minimum >= 8
    field = {}
    active = {}
    for v in graph:
        nearby = [i for i, distance in enumerate(distances) if distance[v] < 4]
        assert len(nearby) <= 1
        active[v] = nearby
        field[v] = path(phases[nearby[0]], distances[nearby[0]][v])[hue[v]] if nearby else hue[v]
    for a, b in graph.edges():
        if active[a] and active[b]:
            assert active[a] == active[b]
        assert field[a] != field[b]
    for i, domain in enumerate(domains):
        assert all(field[v] == PALETTES[phases[i]][hue[v]] for v in domain)
    fourth = {v for v in graph if field[v] == 3}
    assert all(not graph.has_edge(a, b) for a in fourth for b in fourth)
    return dict(construction=kind, vertices=len(graph), edges=len(graph.edges()),
                separator_vertices=len(separator), domains=len(domains),
                minimum_domain_distance=minimum, prescribed_vertices=sum(map(len, domains)),
                fourth_colour_vertices=len(fourth), complete_shared_field=True,
                every_actual_edge_checked=True)


if __name__ == '__main__':
    assert all(path(p, 4) == [0, 1, 2, 3] for p in range(6))
    print(json.dumps(dict(status='solver-free joint repairs passed',
                         consumers=[check('elbow'), check('loop_and_three_arms')],
                         scope='Separated palette domains in supplied three-coloured flat patches; odd-core chart supply and strict spherical reduction remain open.'), indent=2))
