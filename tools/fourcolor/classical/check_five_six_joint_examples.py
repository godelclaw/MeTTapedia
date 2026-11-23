#!/usr/bin/env python3
"""Replay fixed midpoint, ear and fan examples using actual spherical rotations."""

import json
from pathlib import Path

from check_native_parity_routes import bent_fixture
from check_supplied_fan_geometry import (
    capped_antiprism, fill, native, refine, three_colour, verify_roots,
)
from verify_three_fringe_stall import native as verify_rotation


def faces_from_rotation(rows):
    rings, rho, darts, count = verify_rotation(rows)
    remaining = set(darts)
    faces = []
    while remaining:
        dart = min(remaining)
        face = []
        for _ in range(3):
            remaining.remove(dart)
            face.append(dart[0])
            dart = rho[dart[1], dart[0]]
        faces.append(tuple(face))
    assert len(faces) == count
    return sorted(rings), faces


def flip(map_, a, b):
    faces = map_["triangles"]
    left = next(f for f in faces if (a, b) in zip(f, f[1:] + f[:1]))
    right = next(f for f in faces if (b, a) in zip(f, f[1:] + f[:1]))
    x, y = (next(v for v in f if v not in (a, b)) for f in (left, right))
    assert x != y and not map_["graph"].has_edge(x, y)
    unchanged = [f for f in faces if f not in (left, right)]
    return native(map_["vertices"], unchanged + [(x, a, y), (x, y, b)]), (x, y)


def coarsen(map_):
    rings = map_["rings"]
    start = min(v for v, ring in rings.items() if len(ring) == 5)
    corners = {start}
    pending = [start]
    while pending:
        v = pending.pop()
        for w in rings[v]:
            assert len(rings[w]) == 6
            other = rings[w][(rings[w].index(v) + 3) % 6]
            if other not in corners:
                corners.add(other)
                pending.append(other)
    for v, ring in rings.items():
        contacts = [i for i, w in enumerate(ring) if w in corners]
        if v in corners:
            assert not contacts and len(ring) in (5, 6)
        else:
            assert len(ring) == 6 and len(contacts) == 2
            assert contacts[1] - contacts[0] == 3
    assert len(rings) + 6 == 4 * len(corners)
    coarse = {
        v: [rings[w][(rings[w].index(v) + 3) % 6] for w in rings[v]]
        for v in sorted(corners)
    }
    vertices, faces = faces_from_rotation(coarse)
    smaller = native(vertices, faces)
    assert len(map_["source"]) == 4 * len(smaller["source"])
    return smaller, corners


def icosahedron_colouring(map_):
    """Recognize the two pentagonal rims before applying the known fan law."""
    graph = map_["graph"]
    assert len(graph) == 12 and all(d == 5 for _, d in graph.degree())
    hub = min(graph)
    rim = map_["rings"][hub]
    outer = []
    for i, v in enumerate(rim):
        following = rim[(i + 1) % 5]
        w, = set(graph[v]) & set(graph[following]) - {hub}
        outer.append(w)
    pole, = set(graph) - {hub, *rim, *outer}
    chart = dict(enumerate([hub, pole, *rim, *outer]))
    model = native(*capped_antiprism(5))
    assert {frozenset((chart[u], chart[v])) for u, v in model["graph"].edges()} == {
        frozenset(edge) for edge in graph.edges()
    }
    roots = {3: 4, 9: 10, 11: 2}
    even = fill(model, {v: model["rings"][v].index(root) for v, root in roots.items()})
    field = three_colour(even)
    field.update({v: 3 for v in roots})
    return {chart[v]: c for v, c in field.items()}


def lift(map_, corners, coarse_colours):
    colours = {v: 0 for v in corners}
    for v, ring in map_["rings"].items():
        if v not in corners:
            a, b = (w for w in ring if w in corners)
            colours[v] = coarse_colours[a] ^ coarse_colours[b]
    assert all(colours[a] != colours[b] for a, b in map_["graph"].edges())
    return colours


def add_ears(child, core, pairs):
    faces = list(child["triangles"])
    vertices = list(child["vertices"])
    used = set()
    for a, b in pairs:
        assert a not in used and b not in used and a != b
        used.update((a, b))
        assert len(child["rings"][a]) == len(child["rings"][b]) == 5
        face = next(f for f in faces if set(f) == {core, a, b})
        faces.remove(face)
        ear = max(vertices) + 1
        vertices.append(ear)
        faces.extend((face[i], face[(i + 1) % 3], ear) for i in range(3))
    return native(vertices, faces)


def native_frame(parent, child, core, count):
    degrees = {v: len(ring) for v, ring in parent["rings"].items()}
    assert degrees[core] == 6 + 2 * count and min(degrees.values()) == 3
    assert sum(d % 2 for v, d in degrees.items() if v != core) == 12
    assert all(d in (3, 5, 6) for v, d in degrees.items() if v != core)
    ears = [v for v, d in degrees.items() if d == 3]
    assert len(ears) == count
    assert all(core in parent["rings"][v] for v in ears)
    assert all(degrees[w] == 6 for v in ears for w in parent["rings"][v] if w != core)
    assert len(child["source"]) + 6 * count == len(parent["source"])
    rim = child["rings"][core]
    assert len(rim) == 6 + count
    assert all((rim[i] in child["rings"][w]) == ((j - i) % len(rim) in (1, len(rim) - 1))
               for i in range(len(rim)) for j, w in enumerate(rim))
    assert sum(len(child["rings"][v]) == 6 for v in rim) >= 2
    return dict(vertices=len(degrees), darts=len(parent["source"]), core=core, ears=sorted(ears),
                child_vertices=len(child["vertices"]), child_darts=len(child["source"]),
                rim_degrees=[len(child["rings"][v]) for v in rim])


def extend_ears(parent, field, ears):
    field = field.copy()
    for ear in ears:
        used = {field[v] for v in parent["rings"][ear]}
        field[ear] = min({0, 1, 2, 3} - used)
    assert all(field[a] != field[b] for a, b in parent["graph"].edges())


def original_terminal(map_):
    graph = map_["graph"]
    degrees = dict(graph.degree())
    assert 14 < len(graph) <= 72 and set(degrees.values()) == {5, 6}
    for v, ring in map_["rings"].items():
        if degrees[v] != 6:
            continue
        status = [degrees[w] == 5 for w in ring]
        assert any(status) and not all(status)
        start = status.index(False)
        run = 0
        odd_runs = 0
        for five in status[start + 1:] + status[:start + 1]:
            if five:
                run += 1
            else:
                odd_runs += run % 2
                run = 0
        assert odd_runs

    def induced_fives(path):
        if len(path) == 5:
            if (graph.has_edge(path[-1], path[0]) and path[1] < path[-1]
                    and graph.subgraph(path).number_of_edges() == 5):
                yield path
            return
        for v in graph[path[-1]]:
            if v > path[0] and v not in path:
                yield from induced_fives([*path, v])

    filled = 0
    for start in graph:
        for cycle in induced_fives([start]):
            assert any(degrees[v] == 5 for v in set.intersection(*(set(graph[w]) for w in cycle)))
            filled += 1
    return dict(vertices=len(graph), induced_five_cycles=filled,
                no_all_six_star=True, no_matched_six_rim=True)


def replay():
    raw = json.loads(Path(__file__).with_name("three-fringe-stall.json").read_text())
    child = native(*faces_from_rotation(raw["output_rotation"]))
    restored, diagonal = flip(child, 18, 0)
    assert set(diagonal) == {12, 13}
    coarse, corners = coarsen(restored)
    field = lift(restored, corners, icosahedron_colouring(coarse))

    shifted, diagonal = flip(child, 15, 20)
    assert set(diagonal) == {8, 12}
    double, diagonal = flip(child, 19, 33)
    assert set(diagonal) == {6, 18}
    controls = {}
    for name, case, pairs in [
        ("saved_one_ear", child, [(1, 12)]),
        ("shifted_one_ear", shifted, [(5, 13)]),
        ("two_ears", double, [(1, 12), (5, 33)]),
    ]:
        assert all(restored["graph"].has_edge(a, b) or ((a in corners) != (b in corners))
                   for a, b in case["graph"].edges())
        parent = add_ears(case, 18, pairs)
        receipt = native_frame(parent, case, 18, len(pairs))
        if name == "saved_one_ear":
            assert set(parent["vertices"]) == {int(v) for v in raw["source_rotation"]}
            for v, row in raw["source_rotation"].items():
                ring = parent["rings"][int(v)]
                start = ring.index(row[0])
                assert ring[start:] + ring[:start] == row
        extend_ears(parent, field, receipt["ears"])
        controls[name] = dict(**receipt, coarse_vertices=len(coarse["vertices"]),
                              coarse_darts=len(coarse["source"]), complete_readback=True)

    refined = native(*refine(*capped_antiprism(5), 4)[:2])
    first, outer_marks = coarsen(refined)
    second, inner_marks = coarsen(first)
    lifted = lift(refined, outer_marks, lift(first, inner_marks, icosahedron_colouring(second)))
    assert len(lifted) == len(refined["vertices"])
    sequence = [dict(vertices=len(m["vertices"]), actual_darts=len(m["source"]))
                for m in (refined, first, second)]

    bent = native(*bent_fixture())
    terminal = original_terminal(bent)
    assert (terminal["vertices"] + 6) % 4 != 0
    terminal["hexagonal_fans"] = verify_roots(bent, {24: 25, 31: 27, 2: 0, 14: 13, 18: 17, 22: 23})
    harder, diagonal = flip(bent, 24, 20)
    assert set(diagonal) == {0, 5}
    parent = add_ears(harder, 0, [(28, 24)])
    obstruction = native_frame(parent, harder, 0, 1)
    assert (obstruction["child_vertices"] + 6) % 4 != 0
    roots = {12: 16, 20: 16, 28: 24, 23: 27, 30: 31, 18: 19}
    even = fill(harder, {v: harder["rings"][v].index(root) for v, root in roots.items()})
    mixed = three_colour(even)
    mixed.update({v: 3 for v in roots})
    extend_ears(parent, mixed, obstruction["ears"])
    return dict(repeated_midpoint=sequence, native_controls=controls, original_terminal=terminal,
                native_midpoint_obstruction=dict(**obstruction, mixed_fans=verify_roots(harder, roots),
                                                 parent_complete_readback=True))


if __name__ == "__main__":
    print(json.dumps(replay(), indent=2))
