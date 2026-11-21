#!/usr/bin/env python3
"""Independently replay the shared-port tree's actual native quotient.

The input is the preserved sparse control with three explicit flips.
Contraction, digon suppression and one degree-two deletion act on actual
source darts. Complete target cyclic stars are compared with the Lean
source. No colouring search or colouring table is used.
"""

import argparse
import hashlib
import json
from pathlib import Path
import re

import networkx as nx

from check_native_degree_lists import flip, from_faces, geometry


ROOT = Path(__file__).resolve().parent
LEAN = ROOT.parents[2] / "lean/fourcolor-classical/MettapediaFourColor"
ACTIVE = {0, 1, 2, 6, 9, 12, 13, 14, 17, 21, 23, 26, 27}
RIGID = {3, 15, 16, 18, 20, 22, 24, 30, 40}
CORE = 18


def orbits(permutation):
    unseen, result = set(permutation), []
    while unseen:
        first = min(unseen)
        current, orbit = first, []
        while current not in orbit:
            orbit.append(current)
            current = permutation[current]
        assert current == first
        unseen.difference_update(orbit)
        result.append(orbit)
    return result


def restrict(permutation, keep):
    result = {}
    for dart in keep:
        current = permutation[dart]
        while current not in keep:
            current = permutation[current]
        result[dart] = current
    assert set(result.values()) == keep
    return result


def cyclic_equal(first, second):
    return len(first) == len(second) and any(
        first == second[i:] + second[:i] for i in range(len(second)))


def rows(text):
    return {int(v): list(map(int, re.findall(r"\d+", row)))
            for v, row in re.findall(r"\| (\d+) => ByteArray.mk #\[([^\]]*)\]", text)}


def verify():
    fixture = ROOT / "three-fringe-stall.json"
    source = json.loads(fixture.read_text())["output_rotation"]
    rotation = {int(v): star for v, star in source.items()}
    for u, v in [(15, 20), (14, 35), (17, 23)]:
        rotation = flip(rotation, u, v)
    graph, faces, source_darts = geometry(rotation)
    assert len(graph) == 42 and source_darts == 240 and len(graph[CORE]) == 7
    assert all(len(graph[v]) in (5, 6) for v in graph if v != CORE)
    cluster = ACTIVE | RIGID
    assert nx.is_tree(nx.Graph(graph).subgraph(ACTIVE))
    assert all(not graph[v] & RIGID for v in RIGID)
    assert nx.is_connected(nx.Graph(graph).subgraph(cluster))
    assert nx.is_connected(nx.Graph(graph).subgraph(set(graph) - cluster))

    before_flip = {int(v): star for v, star in source.items()}
    before_flip = flip(flip(before_flip, 15, 20), 14, 35)
    geometry_source = (LEAN / "SharedPortTreeGeometry.lean").read_text()
    post_rows = rows(geometry_source.split("namespace Parent")[0])
    before_flip.update(post_rows)
    assert all(cyclic_equal(before_flip[v], rotation[v]) for v in graph)

    face, = [f for f in faces if set(f) == {18, 5, 13}]
    a, b, c = face
    parent = from_faces([f for f in faces if f != face]
                        + [(a, b, 42), (b, c, 42), (c, a, 42)])
    parent_graph, _, parent_darts = geometry(parent)
    assert parent_darts == 246 and len(parent_graph[CORE]) == 8
    assert sum(len(ns) % 2 for v, ns in parent_graph.items() if v != CORE) == 12
    assert all(len(parent_graph[v]) == 6 for v in parent_graph[42] - {CORE})

    rho = {(v, w): (v, star[(i + 1) % len(star)])
           for v, star in rotation.items() for i, w in enumerate(star)}
    alpha = lambda dart: (dart[1], dart[0])
    phi = {dart: rho[alpha(dart)] for dart in rho}
    quotient = lambda v: CORE if v in cluster else v
    keep = {d for d in rho if quotient(d[0]) != quotient(d[1])}
    phi = restrict(phi, keep)
    rho = {d: phi[alpha(d)] for d in keep}
    while True:
        digon = next((f for f in orbits(phi) if len(f) == 2), None)
        if digon is None:
            break
        d = digon[0]
        keep = set(rho) - {d, alpha(d)}
        rho = restrict(rho, keep)
        phi = {d: rho[alpha(d)] for d in keep}
    raw_darts = len(rho)
    point = next(d for d in rho if quotient(d[0]) == 19)
    assert rho[rho[point]] == point
    removed = {point, alpha(point), rho[point], alpha(rho[point]),
               rho[alpha(point)], alpha(rho[alpha(point)])}
    assert len(removed) == 6
    keep = set(rho) - removed
    rho = restrict(rho, keep)
    phi = {d: rho[alpha(d)] for d in keep}
    assert all(len(f) == 3 for f in orbits(phi))
    target = {quotient(star[0][0]): [quotient(d[1]) for d in star]
              for star in orbits(rho)}
    target_graph, _, target_darts = geometry(target)
    assert len(target) == 20 and raw_darts == 114 and target_darts == 108
    assert len(target_graph[CORE]) == 16
    assert min(map(len, target_graph.values())) == 3
    assert all(len(ns) <= 6 for v, ns in target_graph.items() if v != CORE)
    assert all(len(ns) >= 5 for v, ns in target_graph.items()
               if v != CORE and v not in target_graph[CORE])
    assert sum(len(ns) % 2 for v, ns in target_graph.items() if v != CORE) == 10
    assert any(len(target_graph[v]) <= 4 for v in target_graph[CORE])

    admitted_source = (LEAN / "SharedPortTreeAdmitted.lean").read_text()
    coordinates_raw = re.search(r"def coordinates.*?:= !\[([^\]]*)\]",
                                admitted_source, re.S).group(1)
    coordinates = list(map(int, re.findall(r"\d+", coordinates_raw)))
    target_rows = rows(admitted_source)
    literal = {coordinates[v]: [coordinates[w] for w in star]
               for v, star in target_rows.items()}
    assert set(literal) == set(target)
    assert all(cyclic_equal(literal[v], target[v]) for v in target)
    assert all(d in {(v, w) for v in graph for w in graph[v]} for d in rho)
    return {
        "status": "independent_actual_dart_geometry_replay_passed",
        "fixture_sha256": hashlib.sha256(fixture.read_bytes()).hexdigest(),
        "flips": [[15, 20], [14, 35], [17, 23]],
        "source_vertices": 42,
        "source_darts": source_darts,
        "native_parent_vertices": 43,
        "native_parent_darts": parent_darts,
        "raw_quotient_darts": raw_darts,
        "deleted_degree_two_vertex": 19,
        "target_vertices": 20,
        "target_darts": target_darts,
        "target_core_degree": 16,
        "target_odd_outside": 10,
        "literal_source_and_target_cyclic_stars_match": True,
        "actual_source_dart_ancestry_preserved": True,
        "original_source_reachability": "not proved",
        "colouring_search_used": False,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    arguments = parser.parse_args()
    result = verify()
    text = json.dumps(result, indent=2) + "\n"
    if arguments.output:
        arguments.output.write_text(text)
    print(text, end="")
