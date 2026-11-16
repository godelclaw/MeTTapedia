#!/usr/bin/env python3
"""Replay the degree-three continuation obstruction from literal rotations."""

import json
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def native(raw):
    rings = {int(v): tuple(neighbours) for v, neighbours in raw.items()}
    vertices = set(rings)
    rho = {}
    for v, neighbours in rings.items():
        require(neighbours, "Unused vertex")
        require(len(set(neighbours)) == len(neighbours), "Repeated simple edge")
        require(v not in neighbours, "Loop")
        for i, w in enumerate(neighbours):
            require(w in vertices and v in rings[w], "Unpaired dart")
            rho[v, w] = (v, neighbours[(i + 1) % len(neighbours)])
    darts = set(rho)
    require(set(rho.values()) == darts, "Rotation is not a permutation")
    reached = {min(vertices)}
    todo = list(reached)
    while todo:
        v = todo.pop()
        for w in rings[v]:
            if w not in reached:
                reached.add(w)
                todo.append(w)
    require(reached == vertices, "Disconnected map")
    unseen = set(darts)
    faces = 0
    while unseen:
        first = min(unseen)
        d = first
        orbit = []
        while not orbit or d != first:
            require(d in unseen, "Facial orbit collided")
            unseen.remove(d)
            orbit.append(d)
            d = rho[d[1], d[0]]
        require(len(orbit) == 3, "Nontriangular face")
        faces += 1
    require(len(vertices) - len(darts) // 2 + faces == 2, "Not sphere Euler data")
    return rings, rho, darts, faces


def verify(path):
    data = json.loads(path.read_text())
    source, source_rho, source_darts, source_faces = native(data["source_rotation"])
    target, target_rho, target_darts, target_faces = native(data["output_rotation"])
    core, removed = data["core"], data["removed"]
    require(core in target and removed in source and removed != core, "Wrong marked vertices")
    require(set(target) == set(source) - {removed}, "Wrong retained vertex labels")
    kept = {d for d in source_darts if removed not in d}
    require(target_darts == kept, "Output changes retained original edges")
    for d in kept:
        successor = source_rho[d]
        steps = 1
        while successor not in kept:
            successor = source_rho[successor]
            steps += 1
            require(steps <= len(source), "Missing rotation first return")
        require(target_rho[d] == successor, "Output cyclic order is not the actual first return")
    require(len(source[removed]) == 3 and core in source[removed], "Not a degree-three fringe")
    require(len(source_darts) == len(target_darts) + 6, "Wrong actual dart decrease")
    require(all(len(n) <= 6 for v, n in source.items() if v != core), "Source upper bound fails")
    remote = [v for v in source if v != core and v not in source[core]]
    require(all(len(source[v]) >= 5 for v in remote), "Source remote minimum fails")
    remote_fives = sum(len(source[v]) == 5 for v in remote)
    require(remote_fives <= 12, "Source remote-five budget fails")
    low_before = sorted(v for v, n in source.items() if v != core and len(n) <= 4)
    low_after = sorted(v for v, n in target.items() if v != core and len(n) <= 4)
    require(low_before == [removed] and not low_after, "Not the claimed continuation failure")
    require(len(target[core]) == 7, "Wrong exceptional core degree")
    require(all(len(n) in (5, 6) for v, n in target.items() if v != core), "Other output degrees fail")
    require(len(source) == data["source_vertices"] and len(target) == data["output_vertices"],
            "Wrong fixture cardinalities")
    return {
        "verified": True,
        "source_vertices": len(source),
        "output_vertices": len(target),
        "source_darts": len(source_darts),
        "output_darts": len(target_darts),
        "source_faces": source_faces,
        "output_faces": target_faces,
        "remote_fives": remote_fives,
        "low_before": low_before,
        "low_after": low_after,
        "output_core_degree": len(target[core]),
        "actual_rotation_first_returns_checked": True,
        "lean_proved": False,
    }


if __name__ == "__main__":
    print(json.dumps(verify(Path(__file__).with_name("three-fringe-stall.json")), indent=2))
