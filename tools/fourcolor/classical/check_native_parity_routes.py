#!/usr/bin/env python3
"""Replay native parity paths, oriented turns and complete fan reconstruction.

These three fixed geometric fixtures test the realization of the proved
minimum T-join selection. Their fine quotients are program checks; the
uniform native path and refinement theorems are audited separately in Lean.
"""

import argparse
from functools import lru_cache
import json
from pathlib import Path

import networkx as nx

from check_hexagonal_transport import replay_corridors
from check_supplied_fan_geometry import capped_antiprism, capped_cylinder, native, refine


def paths_and_frames(vertices, faces):
    sphere = native(vertices, faces)
    graph = sphere["graph"]
    assert set(dict(graph.degree()).values()) <= {5, 6}
    odd = sorted(v for v in vertices if graph.degree(v) % 2)
    assert len(odd) == 12
    paths = {}
    for a in odd:
        shortest = nx.single_source_shortest_path(graph, a)
        paths.update({(a, b): shortest[b] for b in odd if a < b})

    @lru_cache(None)
    def best(left):
        if not left:
            return 0, ()
        a = left[0]
        return min(
            (len(paths[a, b]) - 1 + best(tuple(v for v in left if v not in (a, b)))[0],
             ((a, b),) + best(tuple(v for v in left if v not in (a, b)))[1])
            for b in left[1:]
        )

    optimum, matching = best(tuple(odd))
    selected = set()
    for a, b in matching:
        p = paths[a, b]
        selected.symmetric_difference_update(tuple(sorted(e)) for e in zip(p, p[1:]))
    forest = nx.Graph()
    forest.add_nodes_from(vertices)
    forest.add_edges_from(selected)
    assert len(selected) == optimum
    assert all(forest.degree(v) % 2 == graph.degree(v) % 2 for v in vertices)
    assert all(forest.degree(v) == 1 for v in odd)
    assert all(forest.degree(v) in (0, 2) for v in vertices if v not in odd)
    assert nx.is_forest(forest)

    paths, frames, turns = [], [], []
    oriented_faces = {tuple(f[i:] + f[:i]) for f in faces for i in range(3)}
    components = sorted((sorted(c) for c in nx.connected_components(forest)), key=tuple)
    for component in components:
        if len(component) == 1:
            continue
        ends = [v for v in component if forest.degree(v) == 1]
        assert len(ends) == 2
        path = nx.shortest_path(forest, *ends)
        paths.append(path)
        incoming = None
        for a, b in zip(path, path[1:]):
            options = []
            for f in faces:
                if a not in f or b not in f:
                    continue
                idx = f.index(a)
                oriented = f[idx:] + f[:idx]
                if oriented[1] == b:
                    frame, near_a, near_b = tuple(oriented), oriented[2], a
                else:
                    idx = f.index(b)
                    frame = tuple(f[idx:] + f[:idx])
                    near_a, near_b = b, frame[2]
                assert frame in oriented_faces
                options.append((frame, near_a, near_b))
            assert len(options) == 2
            if incoming is not None:
                ring = sphere["rings"][a]
                options = [o for o in options if
                           (ring.index(o[1]) - ring.index(incoming)) % len(ring)
                           not in (0, 1, len(ring) - 1)]
            assert options, (path, a, b, incoming)
            frame, _, incoming = options[0]
            frames.append(frame)
        for a, b, c in zip(path, path[1:], path[2:]):
            ring = sphere["rings"][b]
            assert not graph.has_edge(a, c)
            turns.append((ring.index(c) - ring.index(a)) % len(ring))
    assert len(paths) == 6
    assert len(frames) == optimum
    return paths, frames, optimum, turns


def bent_fixture():
    vertices, faces = capped_antiprism(5)
    owner = {(f[i], f[(i+1) % 3]): j for j, f in enumerate(faces) for i in range(3)}
    new_vertices = list(range(len(vertices) + len(faces)))
    new_faces = []
    for a, b in sorted({tuple(sorted(e)) for e in owner}):
        left, right = len(vertices) + owner[a, b], len(vertices) + owner[b, a]
        new_faces.extend([(a, right, left), (b, left, right)])
    assert sorted(dict(native(new_vertices, new_faces)["graph"].degree()).values()) == [5]*12 + [6]*20
    a, b = 0, 2
    x, y = len(vertices) + owner[a, b], len(vertices) + owner[b, a]
    removed = {(a, y, x), (b, x, y)}
    new_faces = [f for f in new_faces if f not in removed] + [(a, y, b), (a, b, x)]
    return new_vertices, new_faces


def replay():
    cases = [
        ("icosahedral-frequency-three-source", refine(*capped_antiprism(5), 3)[:2]),
        ("six-column-cylinder-height-five", capped_cylinder(6, 5)),
        ("bent-one-flip-truncated-icosahedral-dual", bent_fixture()),
    ]
    results = []
    for name, (vertices, faces) in cases:
        paths, frames, count, turns = paths_and_frames(vertices, faces)
        result = replay_corridors(vertices, faces, frames, 2)
        results.append(dict(name=name, coarse_vertices=len(vertices), coarse_faces=len(faces),
                            paths=paths, oriented_frames=frames, minimum_selected_edges=count,
                            turn_separations=turns, fine_replay=result))
    assert any(t in (2, 4) for t in results[-1]["turn_separations"])
    return dict(status="program-checked", fixtures=results,
                scope="Three fixed physical replays; uniform fan realization on every refined source remains open.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = replay()
    text = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(text)
    print(text)
