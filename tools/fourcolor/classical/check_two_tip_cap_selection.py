#!/usr/bin/env python3
"""Replay the cut choice and the independent-hat quotient on actual spheres.

The opposite-tip cut supplies the proved cap profiles. One other cut
defeats the same guards. Vertex splits also give this wheel a literal
five/six source interpretation, with no assertion of reachability from
the initial all-six wheel operation.
"""
from collections import Counter, defaultdict
from itertools import product
import json
from pathlib import Path
import re

import networkx as nx

from check_cone_apex_readback import model
from check_original_saturated_hinge import oriented, split_vertex
from check_native_adaptive_triangle import cycles

REPOSITORY = Path(__file__).resolve().parents[3]


def source_faces():
    module = (REPOSITORY / "lean/fourcolor-classical/MettapediaFourColor/"
              "TwoTipDistinctControl.lean").read_text()
    rows = {int(v): [int(w) for w in row.split(",")]
            for v, row in re.findall(r"\| (\d+) => ByteArray.mk #\[([^\]]+)\]", module)}
    assert len(rows) == 25 and rows[0] == list(range(15, 25))
    turn = {(v, w): (v, row[(i + 1) % len(row)])
            for v, row in rows.items() for i, w in enumerate(row)}
    face = {d: turn[d[::-1]] for d in turn}
    faces = [tuple(d[0] for d in row) for row in cycles(face)]
    assert all(len(f) == 3 for f in faces)
    return [oriented(list(f)) for f in faces]


def shores(faces, rim):
    incidence = defaultdict(list)
    for i, face in enumerate(faces):
        for a, b in zip(face, face[1:] + face[:1]):
            incidence[frozenset((a, b))].append(i)
    cut = {frozenset((a, b)) for a, b in zip(rim, rim[1:] + rim[:1])}
    graph = nx.Graph()
    graph.add_nodes_from(range(len(faces)))
    for edge, adjacent in incidence.items():
        assert len(adjacent) == 2
        if edge not in cut:
            graph.add_edge(*adjacent)
    sides = list(nx.connected_components(graph))
    assert len(sides) == 2
    for side in sides:
        boundary = {}
        for a, b in zip(rim, rim[1:] + rim[:1]):
            i, = set(incidence[frozenset((a, b))]) & side
            face = faces[i]
            # Cone faces traverse the shared disk edges in reverse.
            if face[(face.index(a) + 1) % 3] == b:
                boundary[b] = a
            else:
                boundary[a] = b
        yield [faces[i] for i in sorted(side)], boundary


def inspect_cut(faces, rim):
    profiles = []
    repairs = []
    for inside, boundary in shores(faces, rim):
        cone = model(inside + [(a, b, 1000) for a, b in boundary.items()])
        degree = cone["graph"].degree
        profiles.append([degree(v) for v in rim])
        for i, root in enumerate(rim):
            order = [root]
            while len(order) < 5:
                order.append(boundary[order[-1]])
            fan_faces = inside + [(root, order[j], order[j + 1]) for j in range(1, 4)]
            fan = model(fan_faces)
            graph = fan["graph"]
            high = [v for v, d in graph.degree if d > 6]
            if len(high) != 2 or any(graph.degree(v) != 7 for v in high):
                continue
            common = [v for v, d in graph.degree if d == 3
                      and all(graph.has_edge(v, w) for w in high)]
            if len(common) != 1:
                continue
            ear, = common
            reduced = graph.subgraph(set(graph) - {ear})
            assert max(dict(reduced.degree).values()) <= 6
            if not (min(dict(reduced.degree).values()) >= 3 and
                    all(d >= 5 or v == root or reduced.has_edge(root, v)
                        for v, d in reduced.degree) and
                    any(reduced.has_edge(root, v) and d <= 4 for v, d in reduced.degree)):
                continue
            assert 2 * (graph.number_of_edges() - reduced.number_of_edges()) == 6
            repairs.append({"root_port": i, "removed_vertex": ear,
                            "both_high_vertices_lowered": sorted(high), "darts_lost": 6})
    return {"cycle": rim, "profiles": sorted(profiles), "common_ear_repairs": repairs}


def source_interpretation(faces):
    """Reinsert the four ears, then expand the marked core by five splits."""
    rim = list(range(15, 25))
    parent = list(faces)
    ears = []
    for i in (1, 3, 6, 8):
        face = next(f for f in parent if set(f) == {0, rim[i], rim[i + 1]})
        parent.remove(face)
        a, b, c = face
        ear = 1002 + len(ears)
        ears.append(ear)
        parent.extend([(a, b, ear), (b, c, ear), (c, a, ear)])
    parent_map = model(parent)
    row = parent_map["rings"][0]
    order = sorted(ears, key=row.index)
    expanded, core = parent[:], {0}
    for i, a in enumerate(order):
        b = order[(i + 1) % 4]
        start = row.index(a)
        span = (row.index(b) - start) % len(row)
        new = 2000 + i
        expanded = split_vertex(expanded, 0,
                                [row[(start + j) % len(row)] for j in range(span + 1)], new)
        core.add(new)
    row = model(expanded)["rings"][0]
    assert len(row) == 8
    i = next(i for i, a in enumerate(row) if a in ears and row[(i + 4) % 8] in ears)
    expanded = split_vertex(expanded, 0, [row[(i + j) % 8] for j in range(5)], 2004)
    core.add(2004)
    graph = model(expanded)["graph"]
    assert Counter(d for _, d in graph.degree) == {5: 12, 6: 22}
    assert nx.is_connected(graph.subgraph(core))
    projected = [[0 if v in core else v for v in face] for face in expanded]
    assert sorted(oriented(f) for f in projected if len(set(f)) == 3) == sorted(
        oriented(f) for f in parent)
    # The four actual degree-three ears are independent, and deleting them
    # gives the original oriented faces, not just the same vertex degrees.
    assert parent_map["graph"].subgraph(ears).number_of_edges() == 0
    restored = [f for f in parent if not set(f) & set(ears)]
    for ear in ears:
        restored.append(tuple(parent_map["rings"][ear][::-1]))
    assert sorted(oriented(f) for f in restored) == sorted(oriented(f) for f in faces)
    return {"vertices": len(graph), "darts": 2 * graph.number_of_edges(),
            "connected_core_vertices": len(core), "reinserted_ears": ears,
            "exact_face_quotient": True, "all_six_wheel_history_established": False}


def independent_hats():
    """Build a 30-vertex sphere with a chordless twelve-port exterior."""
    rim = list(range(13, 23))
    hats = list(range(1, 11))
    extras = {0: 11, 5: 12}
    outer = []
    faces = [(0, rim[(i + 1) % 10], rim[i]) for i in range(10)]
    for i, petal in enumerate(rim):
        if i in extras:
            outer.append(extras[i])
            faces.extend([(petal, hats[i], extras[i]), (petal, extras[i], hats[i - 1])])
        else:
            faces.append((petal, hats[i], hats[i - 1]))
        outer.append(hats[i])
        faces.append((petal, rim[(i + 1) % 10], hats[i]))
    inner = list(range(23, 29))
    j = 0
    for i, port in enumerate(outer):
        if i % 2 == 0:
            faces.append((port, inner[(j + 1) % 6], inner[j]))
            j = (j + 1) % 6
        faces.append((port, outer[(i + 1) % 12], inner[j]))
    faces.extend((29, inner[i], inner[(i + 1) % 6]) for i in range(6))
    graph = model(faces)["graph"]
    assert len(graph) == 30 and Counter(d for _, d in graph.degree) == {5: 16, 6: 13, 10: 1}
    assert all(graph.degree(v) == (6 if i in extras else 5) for i, v in enumerate(rim))
    assert all(graph.subgraph(outer).degree(v) == 2 for v in outer)
    cluster = {0, *rim, *outer[1::2]}
    assert nx.is_connected(graph.subgraph(cluster))
    outside = set(graph) - cluster
    assert nx.is_connected(graph.subgraph(outside))
    projected = [tuple(0 if v in cluster else v for v in face) for face in faces]
    child = model([f for f in projected if len(set(f)) == 3])["graph"]
    assert child.degree(0) == 12 and all(child.degree(v) == 3 for v in outer[::2])
    assert len(child) == 14 and child.number_of_edges() < graph.number_of_edges()
    return {"vertices": len(graph), "child_vertices": len(child), "core_degree": child.degree(0),
            "low_ports": len(outer[::2]), "darts_lost": 2 * (graph.number_of_edges() -
                                                            child.number_of_edges())}


def main():
    faces = source_faces()
    graph = model(faces)["graph"]
    cuts = []
    for p, q in product((19, 20), (24, 15)):
        rim = [0, p, 7, 1, q]
        assert graph.subgraph(rim).number_of_edges() == 5
        assert not any(d == 5 and all(graph.has_edge(v, r) for r in rim)
                       for v, d in graph.degree)
        cuts.append(inspect_cut(faces, rim))
    assert cuts[0]["profiles"] == [[7, 4, 5, 5, 5], [7, 5, 5, 5, 4]]
    assert cuts[-1]["profiles"] == [[7, 4, 6, 4, 6], [7, 6, 4, 6, 4]]
    assert len(cuts[-1]["common_ear_repairs"]) == 2
    print(json.dumps({"cuts": cuts, "five_six_source": source_interpretation(faces),
                      "independent_hat_control": independent_hats(),
                      "colouring_search": False}, indent=2))


if __name__ == "__main__":
    main()
