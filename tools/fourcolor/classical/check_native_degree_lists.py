#!/usr/bin/env python3
"""Replay the geometric obstruction to saturated degree-list selection.

Two flips of the preserved sparse control give a five/six offcore sphere.
For every independent rigid set containing its exceptional core, all
saturated active components touching that core are Gallai trees. This
refutes the proposed non-Gallai supplier, not joint witness reconstruction.

Python checks maximal sets using NetworkX. Independent C code checks every
set and computes biconnected blocks directly. No colouring search is used.
"""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

import networkx as nx


ROOT = Path(__file__).resolve().parent


def geometry(rotation):
    graph = {v: set(star) for v, star in rotation.items()}
    assert all(len(graph[v]) == len(rotation[v]) and v not in graph[v] for v in graph)
    assert all(v in graph[w] for v in graph for w in graph[v])
    turn = {(v, w): (v, star[(i + 1) % len(star)])
            for v, star in rotation.items() for i, w in enumerate(star)}
    face = {edge: turn[edge[1], edge[0]] for edge in turn}
    unseen, faces = set(face), []
    while unseen:
        first = min(unseen)
        current, orbit = first, []
        while current not in orbit:
            orbit.append(current)
            current = face[current]
        assert current == first and len(orbit) == 3
        unseen.difference_update(orbit)
        faces.append(tuple(edge[0] for edge in orbit))
    assert len(graph) - len(turn) // 2 + len(faces) == 2
    assert nx.is_connected(nx.Graph(graph))
    return graph, faces, len(turn)


def from_faces(faces):
    successor = {}
    for a, b, c in faces:
        assert len({a, b, c}) == 3
        for v, before, after in ((b, a, c), (c, b, a), (a, c, b)):
            assert (v, before) not in successor
            successor[v, before] = after
    graph = {}
    for v, w in successor:
        graph.setdefault(v, set()).add(w)
    rotation = {}
    for v, neighbours in graph.items():
        current = first = min(neighbours)
        orbit = []
        while current not in orbit:
            orbit.append(current)
            current = successor[v, current]
        assert current == first and set(orbit) == neighbours
        rotation[v] = orbit
    geometry(rotation)
    return rotation


def flip(rotation, u, v):
    graph, faces, _ = geometry(rotation)
    hit = [i for i, face in enumerate(faces) if {u, v} <= set(face)]
    assert len(hit) == 2
    i, j = hit
    first, second = faces[i], faces[j]
    if not any(first[k] == u and first[(k + 1) % 3] == v for k in range(3)):
        u, v = v, u
    x, = set(first) - {u, v}
    y, = set(second) - {u, v}
    assert y not in graph[x]
    retained = [face for k, face in enumerate(faces) if k not in hit]
    return from_faces(retained + [(x, u, y), (y, v, x)])


def gallai(graph):
    for block in nx.biconnected_components(graph):
        part = graph.subgraph(block)
        vertices, edges = len(block), part.number_of_edges()
        clique = edges == vertices * (vertices - 1) // 2
        odd_cycle = (vertices % 2 == 1 and edges == vertices
                     and all(degree == 2 for _, degree in part.degree()))
        if not clique and not odd_cycle:
            return False
    return True


def checksum(masks):
    total = xor = count = 0
    for mask in masks:
        count += 1
        total = (total + mask) % (1 << 64)
        xor ^= mask
    return {"independent_sets": count, "mask_sum": total, "mask_xor": xor}


def all_masks(adjacency, eligible, chosen):
    yield chosen
    while eligible:
        bit = eligible & -eligible
        eligible ^= bit
        v = bit.bit_length() - 1
        yield from all_masks(adjacency, eligible & ~adjacency[v], chosen | bit)


def verify():
    fixture = ROOT / "three-fringe-stall.json"
    data = json.loads(fixture.read_text())
    rotation = {int(v): star for v, star in data["output_rotation"].items()}
    positive_controls = [rotation]
    rotation = flip(rotation, 15, 20)
    positive_controls.append(rotation)
    rotation = flip(rotation, 14, 35)
    graph, faces, darts = geometry(rotation)
    assert len(graph) == 42 and darts == 240 and len(graph[18]) == 7
    assert all(len(graph[v]) in (5, 6) for v in graph if v != 18)
    assert len(graph[5]) == len(graph[13]) == 5
    ear_face, = [face for face in faces if set(face) == {18, 5, 13}]
    a, b, c = ear_face
    parent = from_faces([face for face in faces if face != ear_face]
                        + [(a, b, 42), (b, c, 42), (c, a, 42)])
    parent_graph, _, parent_darts = geometry(parent)
    assert parent_darts == 246 and len(parent_graph[18]) == 8
    assert min(map(len, parent_graph.values())) == 3
    assert all(len(parent_graph[v]) <= 6 for v in parent_graph if v != 18)
    assert all(len(parent_graph[v]) >= 5 for v in parent_graph
               if v != 18 and v not in parent_graph[18])
    assert sum(len(parent_graph[v]) % 2 for v in parent_graph if v != 18) == 12
    assert [v for v in sorted(parent_graph) if v != 18 and len(parent_graph[v]) == 3] == [42]
    assert all(len(parent_graph[v]) == 6 for v in parent_graph[42] - {18})

    available = set(graph) - graph[18] - {18}
    allowed = nx.Graph(graph).subgraph(available)
    maximal_masks = []
    for clique in nx.find_cliques(nx.complement(allowed)):
        rigid = {18, *clique}
        assert all(not (graph[v] & rigid) for v in rigid)
        maximal_masks.append(sum(1 << v for v in rigid))
        active = {v for v in graph if v not in rigid
                  and len(graph[v] & rigid) >= len(graph[v]) - 3}
        induced = nx.Graph(graph).subgraph(active)
        for component in nx.connected_components(induced):
            if component & graph[18]:
                assert gallai(induced.subgraph(component))
    python_maximal = checksum(maximal_masks)
    adjacency = [sum(1 << w for w in graph[v]) for v in range(42)]
    allowed_mask = sum(1 << v for v in available)
    python_all = checksum(all_masks(adjacency, allowed_mask, 1 << 18))

    payload = "\n".join(map(str, adjacency)) + "\n"
    with tempfile.TemporaryDirectory() as directory:
        executable = Path(directory) / "verify"
        subprocess.run(["cc", "-O2", "-Wall", "-Wextra", "-o", str(executable),
                        str(ROOT / "check_native_degree_lists.c")], check=True)
        c_maximal = json.loads(subprocess.check_output([str(executable)], input=payload, text=True))
        c_all = json.loads(subprocess.check_output([str(executable), "all"], input=payload, text=True))
        positives = []
        for control in positive_controls:
            control_graph, _, _ = geometry(control)
            rows = [sum(1 << w for w in control_graph[v]) for v in range(42)]
            control_payload = "\n".join(map(str, rows)) + "\n"
            result = json.loads(subprocess.check_output(
                [str(executable)], input=control_payload, text=True))
            assert result["non_gallai_components"] > 0
            positives.append(result["non_gallai_components"])
    assert c_maximal.pop("non_gallai_components") == 0
    assert c_all.pop("non_gallai_components") == 0
    assert python_maximal == c_maximal and python_all == c_all
    assert python_maximal["independent_sets"] == 5452
    assert python_all["independent_sets"] == 179686
    canonical = json.dumps({v: sorted(graph[v]) for v in sorted(graph)}, sort_keys=True)
    return {
        "status": "program_checked_counterexample_to_saturated_non_gallai_supplier",
        "fixture_sha256": hashlib.sha256(fixture.read_bytes()).hexdigest(),
        "post_graph_sha256": hashlib.sha256(canonical.encode()).hexdigest(),
        "flips": [{"removed": [15, 20], "added": [8, 12]},
                  {"removed": [14, 35], "added": [7, 15]}],
        "native_parent": {"vertices": 43, "darts": 246, "core_degree": 8,
                          "odd_outside": 12, "isolated_ears": 1},
        "post_ear": {"vertices": 42, "darts": 240, "core_degree": 7},
        "maximal_independent_sets": python_maximal,
        "all_independent_sets": python_all,
        "eligible_non_gallai_components_touching_core": 0,
        "positive_controls_non_gallai_components": positives,
        "original_source_reachability": "not proved",
        "scope": "The degree-saturated non-Gallai supplier fails on this auxiliary map. "
                 "Joint boundary laws can still repair Gallai components or use deficient "
                 "vertices. No obstruction to those operations or to source colourability is proved.",
        "selection_result_Lean_proved": False,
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
