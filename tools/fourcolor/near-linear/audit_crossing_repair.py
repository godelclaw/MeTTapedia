#!/usr/bin/env python3
"""Check the crossing selector's literal sphere and witness formulas.

The geometric selector for the stated boundary class and its joint
reconstruction are proved in Lean. This independent program checks one
nonextendable exterior input and its 24 palette renamings, without exporting
component or strategy tables.
"""
import argparse
import ast
from collections import Counter
from hashlib import sha256
from itertools import permutations
import json
from pathlib import Path
import re

from audit_boundary_observation import components, proper, switch
from audit_five_triangle_collapse import graph
from audit_independent_repair import complete_patch


def literal(source, name):
    match = re.search(r"def " + re.escape(name) + r"[^\n]*:=\s*!?\[", source)
    if not match:
        raise ValueError("Missing literal: " + name)
    start = match.end() - 1
    depth = 0
    for end in range(start, len(source)):
        if source[end] == "[":
            depth += 1
        elif source[end] == "]":
            depth -= 1
            if depth == 0:
                value = re.sub(r"\bc([0-3])\b", r"\1", source[start:end + 1])
                return ast.literal_eval(value)
    raise ValueError("Unclosed literal: " + name)


def verify(here):
    repo = here.parents[2]
    package = repo / "lean/fourcolor-classical/MettapediaFourColor"
    geometry_path = package / "StripHighPortExample.lean"
    example_path = package / "StripCrossingExample.lean"
    repair_path = package / "StripCrossingRepair.lean"
    geometry = geometry_path.read_text()
    star = literal(geometry, "star")
    exterior = dict(enumerate(map(set, literal(geometry, "neighbours"))))
    ambient = dict(enumerate(map(set, star)))
    initial = literal(example_path.read_text(), "initialColours")
    source_path = here / "D0099.conf"
    assert sha256(source_path.read_bytes()).hexdigest() == "932265e50ca2493734dc03f20b4259d6506e968b6cbd8bc16b48f9f53083ae82"
    ring, source_rows = graph(source_path.read_bytes())
    source = dict(enumerate(map(set, source_rows)))
    assert (ring, len(source), len(exterior), len(ambient)) == (11, 19, 31, 39)
    assert all(exterior[v] == ambient[v] & set(exterior) for v in exterior)
    image = lambda i: i if i < ring else i + 20
    assert all(ambient[image(i)] == {image(j) for j in source[i]} for i in range(ring, 19))
    assert all(len(row) >= 5 and len(row) == len(set(row)) for row in star)
    assert all(u not in ambient[u] and u in ambient[v] for u in ambient for v in ambient[u])
    seen = {0}
    todo = [0]
    while todo:
        u = todo.pop()
        fresh = ambient[u] - seen
        seen |= fresh
        todo.extend(fresh)
    assert len(seen) == len(ambient)
    darts = {(u, v) for u in ambient for v in ambient[u]}
    remaining = set(darts)
    faces = []
    while remaining:
        start = next(iter(remaining))
        face = []
        current = start
        while current not in face:
            face.append(current)
            remaining.remove(current)
            u, v = current
            row = star[v]
            current = (v, row[(row.index(u) + 1) % len(row)])
        assert current == start and len(face) == 3
        faces.append(face)
    assert len(ambient) - len(darts) // 2 + len(faces) == 2
    proper(exterior, dict(enumerate(initial)))
    assert initial[:ring] == [0, 1, 0, 1, 0, 2, 1, 0, 1, 3, 1]
    assert complete_patch(source, initial[:ring]) is None
    formula_first = literal(repair_path.read_text(), "firstCore")
    formula_second = literal(repair_path.read_text(), "secondCore")
    branches = Counter()
    for palette in permutations(range(4)):
        C = {v: palette[c] for v, c in enumerate(initial)}
        K = next(K for K in components(exterior, C, palette[:2]) if 0 in K)
        L = next(L for L in components(exterior, C, palette[2:]) if 5 in L)
        assert 6 not in K or 9 not in L
        if 6 not in K:
            pair, root, formula, branch = palette[:2], 0, formula_first, "binary_run"
        else:
            pair, root, formula, branch = palette[2:], 5, formula_second, "complementary_port"
        D, support = switch(exterior, C, pair, root)
        core = [palette[c] for c in formula]
        local = dict(enumerate([D[i] for i in range(ring)] + core))
        proper(source, local)
        whole = D | {image(i): local[i] for i in range(ring, 19)}
        proper(ambient, whole)
        assert all(whole[v] == D[v] for v in exterior)
        branches[branch] += 1
    return {
        "classification": "INDEPENDENT_LITERAL_CONSUMER_CHECK; SCOPED_SELECTOR_PROVED_SEPARATELY_IN_LEAN",
        "source_sha256": sha256(source_path.read_bytes()).hexdigest(),
        "source_sha256_by_path": {
            str(p.relative_to(repo)): sha256(p.read_bytes()).hexdigest()
            for p in [geometry_path, example_path, repair_path, Path(__file__).resolve()]
        },
        "ambient_vertices": len(ambient), "exterior_vertices": len(exterior),
        "partial_vertices": 36, "holes": 3, "faces": len(faces),
        "base_exterior_inputs": 1, "palette_renamings_checked": 24,
        "branches": dict(branches), "initial_source_extension": False,
        "whole_colouring_reconstructed": True, "new_graph_fixture_bytes": 0,
        "new_rank_certificate_bytes": 0, "new_strategy_table_bytes": 0,
        "limits": [
            "One base exterior input and its palette renamings are checked here.",
            "The universal Lean theorem assumes the explicit boundary pattern and an independently specified spherical collar.",
            "The exterior repair is one elementary switch; the lifted joint history has no asserted one-switch bound.",
            "Universal induction-input selection, internally varying families and independent coverage supply remain open."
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
