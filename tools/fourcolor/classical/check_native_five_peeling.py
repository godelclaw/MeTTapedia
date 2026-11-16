#!/usr/bin/env python3
"""Replay actual five-cut peeling on two fixed native cylindrical sources."""
from collections import defaultdict
from itertools import combinations
import json

import networkx as nx

from check_arbitrary_cap_band import assemble, wheel


def native(model):
    incident = defaultdict(list)
    around = defaultdict(set)
    for f, triangle in enumerate(model['triangles']):
        for e in combinations(triangle, 2):
            incident[frozenset(e)].append(f)
        for v in triangle:
            around[v].add(f)
    dual = nx.Graph()
    dual.add_nodes_from(range(len(model['triangles'])))
    dual.add_edges_from(incident.values())
    orders = {}
    for f, triangle in enumerate(model['triangles']):
        orders[f] = [next(g for g in incident[frozenset((triangle[i], triangle[(i+1)%3]))]
                          if g != f) for i in range(3)]
    return dual, incident, around, orders


def outer_boundary(shore, orders):
    rho = {}
    for f in shore:
        star = [g for g in orders[f] if g in shore]
        assert len(star) in (2, 3)
        rho.update({(f, g): (f, star[(i+1)%len(star)]) for i, g in enumerate(star)})
    phi = {d: rho[(d[1], d[0])] for d in rho}
    # Start at the actual local splice across a missing neighbour, retaining
    # orientation even when both faces of a terminal pentagon meet every port.
    ports = {f for f in shore if sum(g in shore for g in orders[f]) == 2}
    assert len(ports) == 5
    f = min(ports)
    missing = next(i for i, g in enumerate(orders[f]) if g not in shore)
    root = (f, orders[f][(missing+1)%3])
    assert root in phi
    d = root
    circuit = []
    while d not in circuit:
        circuit.append(d)
        d = phi[d]
    assert d == root
    result = [d[0] for d in circuit]
    assert ports <= set(result)
    assert len(result) == len(set(result))
    successor = {v: result[(i+1)%len(result)] for i, v in enumerate(result)}
    for v in ports:
        missing = next(i for i, g in enumerate(orders[v]) if g not in shore)
        assert successor[v] == orders[v][(missing+1)%3]
    return result


def run(height, row_index, twist):
    model = assemble(wheel(5), wheel(5), height, twist)
    dual, incident, around, orders = native(model)
    row = [('row', row_index, i) for i in range(5)]
    opened = dual.copy()
    opened.remove_edges_from(incident[frozenset((row[i], row[(i+1)%5]))] for i in range(5))
    initial = sorted(nx.connected_components(opened), key=lambda s: (len(s), min(s)))
    traces = []
    for shore in initial:
        trace = []
        while True:
            outside = set(dual)-shore
            edges = [(a,b) for a,b in dual.edges() if (a in shore) != (b in shore)]
            assert len(edges) == 5 and len({v for e in edges for v in e}) == 10
            assert nx.is_connected(dual.subgraph(shore)) and nx.is_connected(dual.subgraph(outside))
            assert nx.cycle_basis(dual.subgraph(shore)) and nx.cycle_basis(dual.subgraph(outside))
            boundary = outer_boundary(shore, orders)
            touched = {v for v, faces in around.items() if faces & shore and faces-shore}
            lengths = sorted(model['graph'].degree(v) for v in touched)
            assert len(touched) == 5
            if len(shore) == 5:
                assert len(boundary) == 5 and lengths == [5]*5
                trace.append(dict(shore=5, boundary=5, transition_faces=lengths, terminal=True))
                break
            assert len(boundary) == 10
            assert dual.subgraph(boundary).number_of_edges() == 10
            inner = shore-set(boundary)
            assert len(inner) == len(shore)-10 and inner
            inward = [(a,b) for a,b in dual.edges() if (a in inner) != (b in inner)]
            assert len(inward) == 5 and len({v for e in inward for v in e}) == 10
            assert nx.is_connected(dual.subgraph(inner)) and nx.cycle_basis(dual.subgraph(inner))
            new_outside = outer_boundary(set(dual)-inner, orders)
            assert set(new_outside) == set(boundary)
            old_ports = {v for v in boundary if any(w not in shore for w in orders[v])}
            inward_targets = {b if a in inner else a for a, b in inward}
            assert len(old_ports) == len(inward_targets) == 5
            assert not old_ports & inward_targets
            assert old_ports | inward_targets == set(boundary)
            assert all(w not in inner for v in old_ports for w in orders[v])
            old_darts = {(v, boundary[(i+1)%len(boundary)]) for i, v in enumerate(boundary)}
            new_darts = {(v, new_outside[(i+1)%len(new_outside)])
                         for i, v in enumerate(new_outside)}
            assert new_darts == {(b, a) for a, b in old_darts}
            successor = {v: new_outside[(i+1)%len(new_outside)]
                         for i, v in enumerate(new_outside)}
            assert all(successor[v] == boundary[(i-1)%len(boundary)]
                       for i, v in enumerate(boundary))
            trace.append(dict(shore=len(shore), boundary=10, next_shore=len(inner),
                              inward_width=5, same_outer_interface=True, exact_reversed_interface=True,
                              disjoint_port_partition=True, transition_faces=lengths))
            shore = inner
        traces.append(trace)
    return dict(source_vertices=len(model['vertices']), height=height,
                row=row_index, twist=twist, traces=traces)


if __name__ == '__main__':
    checks = [run(*args) for args in [(2,1,2),(5,2,4)]]
    print(json.dumps(dict(status='actual inward peeling controls passed', cases=checks,
                         scope='Two preserved nontrivial cylindrical fixtures, both shores. Not universal recognition or a colouring proof.'), indent=2))
