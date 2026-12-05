#!/usr/bin/env python3
"""Replay geometric recognition, coupled colouring and its two-ear limit."""

from collections import Counter, defaultdict
from itertools import combinations
import json
from pathlib import Path
import re

import networkx as nx

from check_five_six_joint_examples import add_ears, extend_ears, flip, native_frame
from check_native_parity_routes import bent_fixture
from check_supplied_fan_geometry import capped_cylinder, fill, native, old_edge, three_colour


def face_centres(vertices, faces):
    start = max(vertices) + 1
    incident = {(face[i], face[(i + 1) % 3]): start + j
                for j, face in enumerate(faces) for i in range(3)}
    assert len(incident) == 3 * len(faces)
    new_faces = []
    for a, b in sorted(incident):
        if a < b:
            left, right = incident[a, b], incident[b, a]
            new_faces.extend([(a, right, left), (b, left, right)])
    return native(vertices + list(range(start, start + len(faces))), new_faces), incident


def topped_cylinder(width, height):
    """Restore alternate spokes at the upper cap of the face-centre refinement."""
    coarse = native(*capped_cylinder(width, height))
    child, incident = face_centres(coarse["vertices"], coarse["triangles"])
    for i in range(0, width - 1, 2):
        v = coarse["rings"][0][i]
        child, inverse = flip(child, incident[0, v], incident[v, 0])
        assert set(inverse) == {0, v}
    ring = child["rings"][0]
    pairs = [(ring[i - 1], v) for i, v in enumerate(ring)
             if len(child["rings"][ring[i - 1]]) == len(child["rings"][v]) == 5]
    assert len(pairs) == {5: 1, 6: 3}[width]
    return add_ears(child, 0, pairs), child


def recognise_corners(child, core):
    """The one marked corner of a single exterior face fixes all others."""
    faces = [f for f in child["triangles"] if core not in f]
    incident = defaultdict(list)
    for i, face in enumerate(faces):
        for edge in combinations(sorted(face), 2):
            incident[edge].append(i)
    dual = nx.Graph()
    dual.add_nodes_from(range(len(faces)))
    for neighbours in incident.values():
        assert len(neighbours) in (1, 2)
        if len(neighbours) == 2:
            dual.add_edge(*neighbours)
    steps = list(nx.bfs_edges(dual, 0))
    assert len(steps) + 1 == len(faces)
    for seed in faces[0]:
        marks = {v: v == seed for v in faces[0]}
        for before, after in steps:
            common = set(faces[before]) & set(faces[after])
            opposite, = set(faces[after]) - common
            on_edge = sum(marks[v] for v in common)
            if marks.setdefault(opposite, on_edge == 0) + on_edge != 1:
                break
        else:
            assert set(marks) == set(child["vertices"]) - {core}
            removed = {v for v in marks if marks[v]}
            if not child["graph"].subgraph(removed).number_of_edges():
                yield removed


def coupled_field(graph, core, removed):
    """Fix the rim in two colours, copy one value and finish by distance."""
    outside = graph.subgraph(set(graph) - removed - {core})
    assert max(dict(outside.degree()).values()) <= 3
    boundary = set(graph[core]) - removed
    rim = outside.subgraph(boundary)
    if not nx.is_bipartite(rim):
        return None
    initial = nx.bipartite.color(rim)
    interior = outside.subgraph(set(outside) - boundary)
    for root in sorted(interior):
        for a in sorted(set(outside[root]) & boundary):
            for seed in sorted(interior[root]):
                if set(outside[seed]) & boundary:
                    continue
                work = interior.subgraph(set(interior) - {seed})
                distance = nx.single_source_shortest_path_length(work, root)
                if len(distance) != len(work):
                    continue
                field = initial | {seed: initial[a]}
                for v in sorted(distance, key=lambda x: (-distance[x], x)):
                    field[v] = min({0, 1, 2} - {field[w] for w in outside[v] if w in field})
                field[core] = 2
                assert all(field[u] != field[v] for u, v in graph.edges()
                           if u in field and v in field)
                return field, (a, root, seed)
    return None


def triangulate(ring, field):
    """Clip an ear whose colour still occurs elsewhere on the polygon."""
    while len(ring) > 3:
        count = Counter(field[v] for v in ring)
        i = next(i for i, v in enumerate(ring) if count[field[v]] > 1 and
                 len({field[ring[i - 1]], field[v], field[ring[(i + 1) % len(ring)]]}) == 3)
        yield ring[i - 1], ring[i], ring[(i + 1) % len(ring)]
        del ring[i]
    yield tuple(ring)


def coloured_fill(child, corners, field):
    """Fill the holes with three-coloured links and keep any two-colour holes."""
    deleted = {v for v in corners if len({field[w] for w in child["rings"][v]}) == 3}
    assert deleted
    faces = [f for f in child["triangles"] if not deleted.intersection(f)]
    filled = [None] * len(faces)
    for hub in sorted(deleted):
        ring = list(reversed(child["rings"][hub]))
        for tri in triangulate(ring.copy(), field):
            faces.append(tri)
            filled.append((hub, ring))

    def edge_of(i, _slot, a, b):
        if filled[i] is not None:
            hub, ring = filled[i]
            if (ring.index(a) - ring.index(b)) % len(ring) not in (1, len(ring) - 1):
                return ("fill", hub, min(a, b), max(a, b))
        return old_edge(a, b)

    output = native(sorted(set(child["vertices"]) - deleted), faces, edge_of)
    for v in corners - deleted:
        field[v] = min({0, 1, 2} - {field[w] for w in child["rings"][v]})
    assert all(field[a] != field[b] for a, b in output["edges"].values())
    assert all(len(r) % 2 == 0 for r in output["rings"].values())
    assert len(child["source"]) - len(output["source"]) == 6 * len(deleted)
    assert all(old_edge(a, b) in output["edges"] for a, b in child["graph"].edges()
               if a not in deleted and b not in deleted)
    field.update({v: 3 for v in deleted})
    return len(deleted), output


def verify_case(parent, child, core, count, lean_rows=None):
    info = native_frame(parent, child, core, count)
    assert (len(child["vertices"]) + 6) % 4 != 0
    assert all(len(child["rings"][v]) in (5, 6) for v in child["vertices"] if v != core)
    assert len({v for e in info["ears"] for v in parent["rings"][e] if v != core}) == 2 * count
    if lean_rows is not None:
        assert lean_rows == parent["rings"]
    choices = list(recognise_corners(child, core))
    options = [(s, coupled_field(child["graph"], core, s)) for s in choices]
    removed, (field, coupling) = next((s, result) for s, result in options if result)
    kept = child["graph"].subgraph(set(child["graph"]) - removed)
    reduced, output = coloured_fill(child, removed, field)
    extend_ears(parent, field, set(info["ears"]))
    return dict(**info, single_face_seeds=3, recognised_corner_sets=len(choices),
                independent_corners=len(removed), coupled_vertices=coupling,
                induced_darts=2 * kept.number_of_edges(),
                filled_corners=reduced, eulerian_vertices=len(output["vertices"]),
                eulerian_darts=len(output["source"]), complete_readback=True)


def subcubic_obstruction(graph, core):
    """Independent corner removal with a retained core gives a finite exact split."""
    names = {v: i for i, v in enumerate(sorted(graph), 1)}
    clauses = [{-names[core]}]
    clauses += [{-names[a], -names[b]} for a, b in graph.edges()]
    for v in set(graph) - {core}:
        for keep in combinations(set(graph[v]) - {core}, 4):
            clauses.append({names[v], *(names[w] for w in keep)})
    clauses = tuple(sorted({tuple(sorted(c)) for c in clauses}, key=lambda c: (len(c), c)))
    splits = 0

    def satisfiable(remaining):
        nonlocal splits
        while remaining:
            first = min(remaining, key=lambda c: (len(c), c))
            if not first:
                return False
            if len(first) != 1:
                splits += 1
                x = first[0]
                return satisfiable(restrict(remaining, x)) or satisfiable(restrict(remaining, -x))
            remaining = restrict(remaining, first[0])
        return True

    def restrict(remaining, x):
        return tuple(tuple(l for l in c if l != -x) for c in remaining if x not in c)

    assert not satisfiable(clauses)
    return dict(variables=len(graph), clauses=len(clauses), binary_splits=splits,
                exact_subcubic_packing_obstruction=True)


def two_ear_control():
    data = json.loads(Path(__file__).with_name("mixed-wheel-supply-obstruction.json").read_text())
    faces = [tuple(f) for f in data["faces"]]
    parent = native(sorted({v for f in faces for v in f}), faces)
    core, ears = data["core"], set(data["ears"])
    child_faces = [f for f in faces if not ears.intersection(f)]
    child_faces.extend(tuple(reversed(parent["rings"][v])) for v in sorted(ears))
    child = native(sorted(set(parent["vertices"]) - ears), child_faces)
    info = native_frame(parent, child, core, 2)
    result = subcubic_obstruction(child["graph"], core)
    roots = {3: 104, 101: 2, 107: 6, 109: 113, 111: 115, 105: 113}
    even = fill(child, {v: child["rings"][v].index(r) for v, r in roots.items()})
    field = three_colour(even) | {v: 3 for v in roots}
    extend_ears(parent, field, ears)
    return dict(**info, **result, mixed_fans=len(roots), eulerian_vertices=len(even["vertices"]),
                eulerian_darts=len(even["source"]), complete_readback=True)


def hexagonal_parity_cut(child, corners):
    """Every hexagonal fan toggles an even number of the marked corners."""
    for ring in child["rings"].values():
        if len(ring) == 6:
            for root in range(6):
                assert (ring[root - 1] in corners) == (ring[(root + 1) % 6] in corners)
    odd = sum(len(child["rings"][v]) % 2 for v in corners)
    assert odd == 9
    return dict(odd_corners=odd, hexagonal_fan_parity_preserved=True)


def replay():
    repo = Path(__file__).resolve().parents[3]
    text = (repo / "lean/fourcolor-classical/MettapediaFourColor/FewEarSubcubicExamples.lean").read_text()
    verified = {}
    for case in ("one", "three"):
        raw = text.split(f"private def {case}Rows", 1)[1].split("| _", 1)[0]
        verified[case] = {int(v): list(map(int, row.split(", ")))
                          for v, row in re.findall(r"\| (\d+) => ByteArray.mk #\[([^\]]*)\]", raw)}
    child, undo = flip(native(*bent_fixture()), 24, 20)
    assert set(undo) == {0, 5}
    one = verify_case(add_ears(child, 0, [(28, 24)]), child, 0, 1, verified["one"])
    parent, child = topped_cylinder(6, 3)
    three = verify_case(parent, child, 0, 3, verified["three"])
    three["hexagonal_parity_cut"] = hexagonal_parity_cut(child, set(range(1, 20)))
    parent, child = topped_cylinder(5, 5)
    long_one = verify_case(parent, child, 0, 1)
    return dict(one_ear=one, three_ears=three, longer_one_ear=long_one,
                two_ear_obstruction=two_ear_control())


if __name__ == "__main__":
    print(json.dumps(replay(), indent=2))
