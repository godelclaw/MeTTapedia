#!/usr/bin/env python3
"""Test strict ear progress, neutral preparation and joint-prefix repair.

The inputs are the pinned triangulated sphere and seven one-edge flips
preserving its source stars, triangle strip and local degree guards. All
colourings are enumerated modulo global palette renaming. Reachability
uses fresh components of each actual current colouring. This is a bounded
program investigation, not a uniform family or geometric supply theorem.
"""

import argparse
import ast
from collections import Counter, deque
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import re
import time

from audit_actual_fibre_supply import (
    FIXTURE, FIXTURE_SHA256, SOURCE_SHA256, TRIANGLE, rows,
    normalized_colourings, palette_normalizers, physical_steps,
)
from audit_boundary_observation import components, proper
from audit_diamond_sources import require
from audit_five_triangle_collapse import graph
from audit_independent_repair import complete_patch
from audit_odd_mesh import cycle_census
from audit_two_port_core import eliminate
from probe_flat_pairs import geometry


FLIPS = (((3, 14), (29, 24)), ((7, 30), (6, 11)),
         ((12, 15), (2, 25)), ((14, 20), (19, 24)),
         ((18, 20), (28, 13)), ((18, 28), (17, 20)),
         ((20, 24), (28, 14)))
EXPECTED_EXTERIORS = (54988, 70244, 47600, 65610, 55020, 41024, 61908, 66300)
EXPECTED_PREFIXES = (25026, 31990, 23668, 30216, 26546, 18638, 28536, 26130)


def canonical(colours):
    names = {}
    return bytes(names.setdefault(c, len(names)) for c in colours)


def flipped_faces(faces, removed, inserted):
    darts, _, _, _ = geometry(faces)
    a, b = removed
    left, c = darts[a, b]
    right, d = darts[b, a]
    require({c, d} == set(inserted), "Flip has different opposite corners")
    require((c, d) not in darts, "Flip diagonal already exists")
    return [f for i, f in enumerate(faces) if i not in (left, right)] + [
        (c, d, b), (d, c, a)]


def union_steps(adj, colouring, ring):
    """Silent components cannot change the boundary-dependent prefix score."""
    mapping = dict(enumerate(colouring))
    boundary = set(range(ring))
    for a, b in combinations(range(4), 2):
        visible = [sorted(block) for block in components(adj, mapping, (a, b))
                   if block & boundary]
        for mask in range(1, 1 << len(visible)):
            out = bytearray(colouring)
            for i, block in enumerate(visible):
                if mask >> i & 1:
                    for v in block:
                        out[v] ^= a ^ b
            yield bytes(out)


def reachable(adj, states, targets, normal, score=None):
    """Reverse BFS; optional forward paths must have nondecreasing score."""
    distance = {c: 0 for c in targets}
    queue = deque(sorted(targets))
    while queue:
        current = queue.popleft()
        for out, _ in physical_steps(adj, current):
            previous = normal(out)
            require(previous in states, "Physical update escaped the proper census")
            if previous in distance or (score and score(previous) > score(current)):
                continue
            distance[previous] = distance[current] + 1
            queue.append(previous)
    return distance


def reconstruct(adj, initial, distance, normal, score=None):
    """Recover a literal path, then cross-check its actual connected supports."""
    current, history = initial, []
    while distance[normal(current)]:
        selected = next(((out, command) for out, command in physical_steps(adj, current)
                         if distance.get(normal(out)) == distance[normal(current)] - 1
                         and (not score or score(out) >= score(current))), None)
        require(selected is not None, "Missing descending physical update")
        out, (a, b, support) = selected
        vertices = [v for v in range(len(adj)) if support >> v & 1]
        require(set(vertices) in components(dict(enumerate(adj)),
                dict(enumerate(current)), (a, b)), "Independent components disagree")
        proper(dict(enumerate(adj)), dict(enumerate(out)))
        command = {"pair": [a, b], "support": vertices}
        if score:
            command.update(prefix_before=score(current), prefix_after=score(out))
        history.append(command)
        current = out
    return current, history


def verify(here):
    start = time.monotonic()
    root = here.parents[2]
    raw_fixture = (root / FIXTURE).read_bytes()
    require(sha256(raw_fixture).hexdigest() == FIXTURE_SHA256, "Fixture pin changed")
    original = rows(raw_fixture.decode(), "star")
    raw_source = (here / "D0099.conf").read_bytes()
    require(sha256(raw_source).hexdigest() == SOURCE_SHA256, "Source pin changed")
    ring, source = graph(raw_source)
    require((ring, len(source), len(original)) == (11, 19, 39), "Unexpected carriers")
    read = lambda v: v if v < ring else v + 20
    require(all(read(v) in original[read(u)] for u, ns in enumerate(source) for v in ns),
            "Source reading misses an edge")
    require(all(original[read(u)] == {read(v) for v in source[u]}
                for u in range(ring, len(source))), "Source core stars are incomplete")

    shell_path = root / "lean/fourcolor-classical/MettapediaFourColor/StripCapEdgeRelease.lean"
    shell = shell_path.read_text()
    edges = ast.literal_eval(re.search(
        r"^def edges[^\n]* :=\s*(\[[\s\S]+?\])", shell, re.M)[1])
    attachment_literal = re.search(r"^def attachments[^\n]* :=\s*!(\[[^\n]+\])", shell, re.M)
    require(attachment_literal is not None, "Missing shell attachments")
    attachments = tuple(frozenset(row) for row in ast.literal_eval(attachment_literal[1]))
    points = (24, 21, 28, 30, 27, 17, 16, 11, 23, 18)
    shell_example = root / "lean/fourcolor-classical/MettapediaFourColor/StripCapEdgeExample.lean"
    literal = ast.literal_eval(re.search(
        r"^def shellPoint[^\n]* := !(\[[^\n]+\])", shell_example.read_text(), re.M)[1])
    require(tuple(literal) == points and len(edges) == 16
            and sum(map(len, attachments)) == 13, "Shell interpretation changed")
    protected = {tuple(sorted((i, (i + 1) % ring))) for i in range(ring)}
    protected |= {tuple(sorted((points[a], points[b]))) for a, b in edges}
    protected |= {tuple(sorted((points[i], j))) for i, ns in enumerate(attachments) for j in ns}
    protected |= {(0, 15), (1, 15), (2, 15), (0, 18), (10, 18)}
    faces = [tuple(f) for f in json.loads(
        (here / "strip-six-phase-example.json").read_text())["whole_faces"]]
    tables = palette_normalizers()
    normal = lambda c: c.translate(tables[tuple(c[v] for v in TRIANGLE)])

    @lru_cache(None)
    def sizes(boundary):
        _, detail = eliminate(source, ring, boundary)
        require(len(detail["stages"]) == 6, "Unexpected ear stages")
        return tuple(len(stage["kept_relation"]) for stage in detail["stages"])

    def prefix(c):
        return next((i for i, n in enumerate(sizes(canonical(c[:ring]))) if n == 0), 6)

    report = {
        "classification": "Bounded program tests; separate generic transport law is Lean checked",
        "fixture": FIXTURE, "fixture_sha256": FIXTURE_SHA256,
        "source_sha256": SOURCE_SHA256,
        "verifier_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "shell_sha256": sha256(shell_path.read_bytes()).hexdigest(),
        "candidate": "Every nonextending exterior colouring has one component-union query strictly increasing the nonempty ear-prefix length.",
        "revisions": ["Permit nondecreasing-prefix preparation before progress.",
                      "Recolour the actual partial map retaining seven core vertices and their joint witness."],
        "cases": [],
        "limits": ["Eight fixed exteriors; no uniform three-switch theorem.",
                   "No zero-charge flatness or minimal-counterexample hypotheses are supplied.",
                   "No independent occurrence supply or integrated coverage branch.",
                   "All states are explored; sample literal histories are independently reconstructed.",
                   "The tests export no source strategy certificate or repair table."]}
    for index, flip in enumerate((None, *FLIPS)):
        case_start = time.monotonic()
        local_faces = faces if flip is None else flipped_faces(faces, *flip)
        _, ns, _, _ = geometry(local_faces)
        ambient = tuple(frozenset(ns[v]) for v in range(39))
        require(flip is not None or ambient == original, "Fixture faces disagree")
        require(all(ambient[v] == original[v] for v in range(31, 39)), "Core star changed")
        exterior = tuple(ns & set(range(31)) for ns in ambient[:31])
        require(all(b in exterior[a] for a, b in protected), "Protected geometry changed")
        require(len(exterior[0]) <= 4 and len(exterior[1]) <= 3, "Degree guard changed")
        require(all(b in exterior[a] for a, b in combinations(TRIANGLE, 2)),
                "Normalization anchors are not a triangle")
        census = cycle_census(local_faces)
        require(census["minimum_degree"] == 5 and census["obstructing_cycles"] == 0,
                "Ambient geometric test failed")
        states, _ = normalized_colourings(exterior)
        require(len(states) == EXPECTED_EXTERIORS[index], "Exterior census changed")
        counts, failures, first = Counter(), Counter(), None
        exterior_adj = dict(enumerate(exterior))
        for c in sorted(states):
            proper(exterior_adj, dict(enumerate(c)))
            score = prefix(c)
            counts[score] += 1
            if score == 6 or any(prefix(out) > score for out, _ in physical_steps(exterior, c)):
                continue
            failures["single_component"] += 1
            queries = list(union_steps(exterior_adj, c, ring))
            if any(prefix(out) > score for out in queries):
                continue
            failures["component_union_query"] += 1
            if first is None:
                first = c
                first_queries = queries
        distance = reachable(exterior, states, {c for c in states if prefix(c) == 6}, normal, prefix)
        require(len(distance) == len(states), "Nondecreasing-prefix repair trapped a state")
        endpoint, history = reconstruct(exterior, first, distance, normal, prefix)
        witness = complete_patch(source, tuple(endpoint[:ring]))
        require(witness is not None, "Source extension has no witness")
        proper(dict(enumerate(ambient)), dict(enumerate(list(endpoint) + witness[ring:])))

        partial = tuple(ns & set(range(38)) for ns in ambient[:38])
        joint_states, _ = normalized_colourings(partial)
        require(len(joint_states) == EXPECTED_PREFIXES[index], "Joint-prefix census changed")
        for c in joint_states:
            proper(dict(enumerate(partial)), dict(enumerate(c)))
        targets = {c for c in joint_states if len({c[v] for v in ambient[38]}) < 4}
        joint_distance = reachable(partial, joint_states, targets, normal)
        require(len(joint_distance) == len(joint_states), "Joint-prefix repair trapped a state")
        hardest = min(c for c, d in joint_distance.items() if d == max(joint_distance.values()))
        endpoint, joint_history = reconstruct(partial, hardest, joint_distance, normal)
        last_colour = min(set(range(4)) - {endpoint[v] for v in ambient[38]})
        proper(dict(enumerate(ambient)), dict(enumerate(list(endpoint) + [last_colour])))
        case = {
            "label": "original" if flip is None else f"flip_{index - 1}",
            "flip": None if flip is None else {"removed": flip[0], "inserted": flip[1]},
            "geometry": census, "normalised_exterior_colourings": len(states),
            "strict_progress_failures": dict(failures),
            "nondecreasing_prefix_distance_counts": dict(sorted(Counter(distance.values()).items())),
            "normalised_joint_prefix_colourings": len(joint_states),
            "joint_prefix_distance_counts": dict(sorted(Counter(joint_distance.values()).items())),
            "sample_prefix_history_independently_reconstructed": True,
            "sample_joint_history_independently_reconstructed": True,
            "seconds": time.monotonic() - case_start}
        if flip is None:
            case["first_strict_progress_failure"] = {
                "colouring": list(first), "boundary": list(first[:ring]),
                "stage_sizes": sizes(canonical(first[:ring])), "prefix": prefix(first),
                "component_union_queries": len(first_queries),
                "successor_prefix_counts": dict(Counter(prefix(out) for out in first_queries)),
                "successful_neutral_preparation": history}
            case["sample_joint_prefix_repair"] = {
                "initial": list(hardest), "history": joint_history,
                "last_vertex_colour": last_colour}
        report["cases"].append(case)
        print(f"{case['label']}: {len(states)} exterior states, "
              f"{failures['component_union_query']} strict-query failures; "
              f"{len(joint_states)} joint states repaired", flush=True)
    report["total_exterior_colourings"] = sum(c["normalised_exterior_colourings"] for c in report["cases"])
    report["total_strict_query_failures"] = sum(c["strict_progress_failures"]["component_union_query"] for c in report["cases"])
    report["total_joint_prefix_colourings"] = sum(c["normalised_joint_prefix_colourings"] for c in report["cases"])
    require((report["total_exterior_colourings"], report["total_strict_query_failures"],
             report["total_joint_prefix_colourings"]) == (462694, 5801, 210750), "Totals changed")
    report["seconds"] = time.monotonic() - start
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    report = verify(Path(__file__).resolve().parent)
    text = json.dumps(report, indent=2) + "\n"
    if args.output:
        args.output.write_text(text)
    print(text, end="")
