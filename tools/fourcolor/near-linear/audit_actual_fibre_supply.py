#!/usr/bin/env python3
"""Check compatible input supply on the existing triangulated-sphere fixture.

Enumerate all colourings of the induced exterior, modulo global palette
renaming. Compute distances to direct full-source extension by actual
single-component switches. No selected repair inputs, abstract matching
substitutions or stored strategy table enter the computation.

This is an independent program check of one fixture, not a Lean theorem
or geometric supply of a reduction family.
"""

import argparse
import ast
from collections import Counter, deque
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, permutations
import json
from pathlib import Path
import re
import time

from audit_boundary_observation import components, proper
from audit_diamond_sources import require
from audit_five_triangle_collapse import graph
from audit_independent_repair import complete_patch
from audit_odd_mesh import cycle_census
from audit_two_port_core import eliminate


FIXTURE = "lean/fourcolor-classical/MettapediaFourColor/StripSixPhaseExample.lean"
FIXTURE_SHA256 = "65ad025f7b840cb51d9cd7fb295d0a2ce4442deda6ee78aa6ac23a7e399fa2be"
SOURCE_SHA256 = "932265e50ca2493734dc03f20b4259d6506e968b6cbd8bc16b48f9f53083ae82"
TRIANGLE = (0, 1, 15)


def rows(text, name):
    found = re.search(rf"^def {name}\b[^\n]* := !(.+)$", text, re.M)
    require(found is not None, "Missing fixture rows: " + name)
    return tuple(frozenset(row) for row in ast.literal_eval(found[1]))


def normalized_colourings(adj):
    """A real triangle removes exactly the global palette-renaming freedom."""
    colours = [-1] * len(adj)
    for v, c in zip(TRIANGLE, range(3)):
        colours[v] = c
    states, nodes = set(), 0

    def visit():
        nonlocal nodes
        nodes += 1
        options = [(v, set(range(4)) - {colours[w] for w in neighbours
                                       if colours[w] >= 0})
                   for v, neighbours in enumerate(adj) if colours[v] < 0]
        if not options:
            states.add(bytes(colours))
            return
        v, choices = min(options, key=lambda row: (len(row[1]), -len(adj[row[0]]), row[0]))
        for c in sorted(choices):
            colours[v] = c
            visit()
            colours[v] = -1

    visit()
    return states, nodes


def palette_normalizers():
    tables = {}
    for triple in permutations(range(4), 3):
        order = (*triple, next(c for c in range(4) if c not in triple))
        tables[triple] = bytes(order.index(c) if c < 4 else c for c in range(256))
    return tables


def physical_steps(adj, colouring):
    """Connected supports are recomputed in this actual current colouring."""
    neighbour_masks = [sum(1 << w for w in neighbours) for neighbours in adj]
    colour_masks = [0] * 4
    for v, c in enumerate(colouring):
        colour_masks[c] |= 1 << v
    for a, b in combinations(range(4), 2):
        remaining = colour_masks[a] | colour_masks[b]
        while remaining:
            todo, support = remaining & -remaining, 0
            while todo:
                bit = todo & -todo
                todo ^= bit
                if support & bit:
                    continue
                support |= bit
                todo |= neighbour_masks[bit.bit_length() - 1] & remaining & ~support
            remaining &= ~support
            out = bytes((b if c == a else a) if support >> v & 1 else c
                        for v, c in enumerate(colouring))
            yield out, (a, b, support)


def verify(here):
    start = time.monotonic()
    root = here.parents[2]
    fixture = root / FIXTURE
    fixture_bytes = fixture.read_bytes()
    require(sha256(fixture_bytes).hexdigest() == FIXTURE_SHA256, "Fixture pin changed")
    exterior, ambient = (rows(fixture_bytes.decode(), name) for name in ("neighbours", "star"))
    raw = (here / "D0099.conf").read_bytes()
    require(sha256(raw).hexdigest() == SOURCE_SHA256, "Source pin changed")
    ring, source = graph(raw)
    require((ring, len(source), len(exterior), len(ambient)) == (11, 19, 31, 39),
            "Unexpected carriers")
    for u in range(31):
        require(exterior[u] == ambient[u] & set(range(31)), "Exterior is not induced")
        require(all(u in exterior[v] for v in exterior[u]), "Asymmetric exterior")
    require(all(v in exterior[u] for u, v in combinations(TRIANGLE, 2)),
            "Normalization anchors are not a triangle")
    read = lambda i: i if i < ring else i + 20
    require(all(read(v) in ambient[read(u)] for u, neighbours in enumerate(source)
                for v in neighbours), "Source reading misses an edge")
    require(all(ambient[read(u)] == {read(v) for v in source[u]}
                for u in range(ring, len(source))), "Core stars are incomplete")

    faces = json.loads((here / "strip-six-phase-example.json").read_text())["whole_faces"]
    face_adj = [set() for _ in ambient]
    for a, b, c in faces:
        for u, v in ((a, b), (b, c), (c, a)):
            face_adj[u].add(v)
            face_adj[v].add(u)
    require(tuple(map(frozenset, face_adj)) == ambient, "Faces and ambient graph disagree")
    geometry = cycle_census(faces)
    require(geometry["minimum_degree"] == 5 and geometry["obstructing_cycles"] == 0,
            "Geometric fixture checks failed")

    states, nodes = normalized_colourings(exterior)
    require((len(states), nodes) == (54988, 182436), "Colouring census changed")
    adj = dict(enumerate(exterior))
    for colouring in states:
        proper(adj, dict(enumerate(colouring)))

    @lru_cache(None)
    def extension_witness(boundary):
        witness = complete_patch(source, boundary)
        symbolic, _ = eliminate(source, ring, boundary)
        require((witness is not None) == (symbolic is not None),
                "Independent source extension tests disagree")
        return witness

    def directly_extends(boundary):
        return extension_witness(boundary) is not None

    seeds = {c for c in states if directly_extends(tuple(c[:ring]))}
    require(len(seeds) == 9884, "Direct extension seed count changed")
    tables = palette_normalizers()

    def normal(c):
        return c.translate(tables[tuple(c[v] for v in TRIANGLE)])

    distance = {c: 0 for c in seeds}
    queue, queries = deque(sorted(seeds)), 0
    while queue:
        current = queue.popleft()
        for out, _ in physical_steps(exterior, current):
            nxt = normal(out)
            require(nxt in states, "A physical step escaped the complete proper census")
            queries += 1
            if nxt not in distance:
                distance[nxt] = distance[current] + 1
                queue.append(nxt)
    require(len(distance) == len(states), "A recolouring fibre misses direct extension")
    histogram = dict(sorted(Counter(distance.values()).items()))
    require(histogram == {0: 9884, 1: 31312, 2: 13505, 3: 287}, "Distances changed")

    # Reconstruct literal physical paths without performing the observational
    # palette normalization as a move. Cross-check the component supports
    # with the independent set-based enumerator.
    hardest = sorted(c for c, d in distance.items() if d == max(histogram))
    corner_first, histories = 0, []
    preparation = Counter()

    def corner_steps(c):
        return [(out, command) for out, command in physical_steps(exterior, c)
                if command[2].bit_count() == 1
                and command[2].bit_length() - 1 in (1, 4, 8)]

    def reconstruct(initial):
        current, history = initial, []
        while distance[normal(current)]:
            target = distance[normal(current)] - 1
            found = next(((out, command) for out, command in physical_steps(exterior, current)
                          if distance[normal(out)] == target), None)
            require(found is not None, "Missing descending physical step")
            out, (a, b, support) = found
            vertices = [v for v in range(31) if support >> v & 1]
            require(set(vertices) in components(adj, dict(enumerate(current)), (a, b)),
                    "Independent component enumerator disagrees")
            proper(adj, dict(enumerate(out)))
            history.append({"pair": [a, b], "support": vertices})
            current = out
        patch = extension_witness(tuple(current[:ring]))
        require(patch is not None, "Final boundary has no source witness")
        whole = list(current) + patch[ring:]
        proper(dict(enumerate(ambient)), dict(enumerate(whole)))
        return history, current, patch

    for initial in hardest:
        d = distance[initial]
        if any(support.bit_count() == 1 and support.bit_length() - 1 in (1, 4, 8)
               and distance[normal(out)] == d - 1
               for out, (_, _, support) in physical_steps(exterior, initial)):
            corner_first += 1
        local = [initial] + [out for out, _ in corner_steps(initial)]
        local += [out for middle in local[1:] for out, _ in corner_steps(middle)]
        if any(distance[normal(c)] <= 1 for c in local):
            preparation["two_corner_preparations_then_one_component"] += 1
        elif any(distance[normal(out)] <= 1
                 for middle, _ in physical_steps(exterior, initial)
                 for out, _ in corner_steps(middle)):
            preparation["one_component_then_corner_then_one_component"] += 1
        elif any(distance[normal(out)] <= 2 for out, _ in corner_steps(initial)):
            preparation["corner_then_two_components"] += 1
        else:
            preparation["neither_preparation_pattern"] += 1
        history, current, patch = reconstruct(initial)
        if len(histories) < 3:
            histories.append({"initial": list(initial), "steps": history,
                              "final_boundary": list(current[:ring]),
                              "core_witness": patch[ring:]})
    for initial, d in distance.items():
        if d != max(histogram):
            reconstruct(initial)

    return {
        "classification": "Independent program check; no new Lean theorem",
        "contract": "Every colouring of the fixed induced exterior reaches direct full-source extension by actual component switches.",
        "fixture": FIXTURE, "fixture_sha256": FIXTURE_SHA256,
        "source_sha256": SOURCE_SHA256,
        "verifier_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "geometry": geometry,
        "palette_normalization_triangle": list(TRIANGLE),
        "palette_normalization_role": "Observation only; reconstructed histories contain actual switches on the original palette.",
        "normalised_exterior_colourings": len(states),
        "labelled_exterior_colourings": 24 * len(states),
        "enumeration_nodes": nodes, "direct_extension_seeds": len(seeds),
        "all_fibres_reach_extension": len(distance) == len(states),
        "single_component_distance_counts": histogram,
        "directed_physical_queries": queries,
        "hardest_colourings_independently_reconstructed": len(hardest),
        "exterior_colourings_independently_reconstructed": len(distance),
        "hardest_colourings_with_descending_corner_singleton": corner_first,
        "hardest_preparation_pattern_counts": dict(preparation),
        "sample_histories": histories,
        "seconds": time.monotonic() - start,
        "limits": [
            "One fixed planar exterior; no uniform three-switch theorem.",
            "Zero-charge flat-neighbourhood and minimal-counterexample hypotheses are not supplied.",
            "No independent occurrence supply or general replacement-class preservation theorem.",
            "No source reducibility certificate or stored strategy table is exported.",
            "No catalogue entry or classical certificate dependency is removed."
        ]
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    report = verify(Path(__file__).resolve().parent)
    text = json.dumps(report, indent=2) + "\n"
    if args.output:
        args.output.write_text(text)
    print(text, end="")
