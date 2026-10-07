#!/usr/bin/env python3
"""Test preparation from every colouring of the actual three-hole map.

The source's five retained vertices are relatively degree-three. This
program checks their exact peel order, the greedy witness for every
exterior input, and physical reachability of simultaneous hole restoration
on one pinned sphere. No strategy table is exported. The uniform lifting
law is proved separately in Lean; full repair and coverage remain open.
"""

import argparse
from collections import Counter
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import time

from audit_actual_fibre_supply import (
    FIXTURE, FIXTURE_SHA256, SOURCE_SHA256, TRIANGLE, rows,
    normalized_colourings, palette_normalizers,
)
from audit_boundary_observation import proper
from audit_diamond_sources import require
from audit_five_triangle_collapse import graph
from audit_joint_prefix_supply import reachable, reconstruct


HOLES = (31, 33, 36)
PEEL = (32, 34, 35, 37, 38)


def verify(here):
    start = time.monotonic()
    root = here.parents[2]
    raw = (root / FIXTURE).read_bytes()
    require(sha256(raw).hexdigest() == FIXTURE_SHA256, "Fixture pin changed")
    source = (here / "D0099.conf").read_bytes()
    require(sha256(source).hexdigest() == SOURCE_SHA256, "Source pin changed")
    ring, patch = graph(source)
    require((ring, len(patch)) == (11, 19), "Unexpected source carriers")
    ambient = rows(raw.decode(), "star")
    read = lambda v: v if v < ring else v + 20
    require(all(ambient[read(v)] == {read(w) for w in patch[v]}
                for v in range(ring, len(patch))), "Source core stars differ")
    kept = tuple(v for v in range(len(ambient)) if v not in HOLES)
    rename = {v: i for i, v in enumerate(kept)}
    partial = tuple(frozenset(rename[w] for w in ambient[v] if w in rename) for v in kept)
    remaining, degrees = set(kept), []
    for v in PEEL:
        degree = len(ambient[v] & remaining)
        require(degree <= 3, "Relative four-colour peel failed")
        degrees.append(degree)
        remaining.remove(v)
    require(remaining == set(range(31)), "Peel changed the retained exterior")
    states, nodes = normalized_colourings(partial)
    require(len(states) == 240990, "Three-hole census changed")
    exterior_inputs = {c[:31] for c in states}
    require(len(exterior_inputs) == 54988, "Exterior projection census changed")

    def greedy(c):
        avoid = lambda *used: min(set(range(4)) - set(used))
        a7 = avoid(c[0], c[1], c[10])
        a6 = avoid(c[9], c[10], a7)
        a4 = avoid(c[8], c[9], a6)
        a3 = avoid(c[4], c[5], c[6])
        a1 = avoid(c[8], a3, a4)
        return c + bytes((a1, a3, a4, a6, a7))

    for c in exterior_inputs:
        initial = greedy(c)
        require(initial in states, "Greedy witness escaped the proper census")
        proper(dict(enumerate(partial)), dict(enumerate(initial)))

    def complete(c):
        full = {v: c[i] for i, v in enumerate(kept)}
        choices = [set(range(4)) - {full[w] for w in ambient[v] if w in full} for v in HOLES]
        for colours in product(*(sorted(options) for options in choices)):
            if colours[1] == colours[2]:
                continue
            return [full[v] if v in full else colours[HOLES.index(v)]
                    for v in range(len(ambient))]
        return None

    targets = {c for c in states if complete(c) is not None}
    tables = palette_normalizers()
    normal = lambda c: c.translate(tables[tuple(c[v] for v in TRIANGLE)])
    distance = reachable(partial, states, targets, normal)
    require(len(distance) == len(states), "A physical three-hole repair class is trapped")
    counts = dict(sorted(Counter(distance.values()).items()))
    maximum = max(distance.values())
    hardest = min(c for c, d in distance.items() if d == maximum)
    endpoint, history = reconstruct(partial, hardest, distance, normal)
    full = complete(endpoint)
    require(full is not None, "Physical endpoint has no joint completion")
    proper(dict(enumerate(ambient)), dict(enumerate(full)))
    for step in history:
        step["support"] = [kept[v] for v in step["support"]]
    return {
        "classification": "Bounded program test; separate structural lifting theorem is Lean checked",
        "fixture": FIXTURE, "fixture_sha256": FIXTURE_SHA256,
        "source_sha256": SOURCE_SHA256,
        "verifier_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "holes": HOLES, "relative_peel": PEEL, "peel_degrees": degrees,
        "actual_partial_vertices": len(kept), "normalised_partial_colourings": len(states),
        "enumeration_nodes": nodes, "exterior_inputs_with_greedy_witness": len(exterior_inputs),
        "joint_completion_targets": len(targets), "physical_repair_distance_counts": counts,
        "all_partial_states_reached": len(distance) == len(states),
        "sample_literal_history_independently_checked": True,
        "sample": {"active_vertex_order": kept, "initial": list(hardest),
                   "history_with_ambient_supports": history, "whole_colouring": full},
        "strategy_certificate_bytes": 0,
        "limits": ["One pinned sphere, not a uniform hole-restoration theorem.",
                   "Every greedy input and every proper partial state is covered by the state search.",
                   "One hardest literal history and its whole endpoint are independently checked.",
                   "No near-linear scheduling or runtime bound.",
                   "No flatness, minimal-counterexample supply, or integrated coverage branch."],
        "seconds": time.monotonic() - start,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = verify(Path(__file__).resolve().parent)
    if args.output:
        args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({key: result[key] for key in (
        "normalised_partial_colourings", "exterior_inputs_with_greedy_witness",
        "joint_completion_targets", "physical_repair_distance_counts", "seconds")}, indent=2))
