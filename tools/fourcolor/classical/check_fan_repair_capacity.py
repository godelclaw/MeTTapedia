#!/usr/bin/env python3
"""Replay the native fan-capacity obstruction and its mixed repair.

The obstruction is a counting argument quantified over all independent
hexagonal fan programmes. The twelve supplied mixed root choices are checked
on the same sphere, including complete colouring reconstruction. No solver
or colouring table is used.
"""
import hashlib
import json
import re
from collections import Counter
from itertools import combinations
from pathlib import Path

from check_supplied_fan_geometry import capped_antiprism, refine, native, verify_roots


def main():
    directory = Path(__file__).resolve().parents[3] / "lean/fourcolor-classical/MettapediaFourColor"
    geometry = directory / "HexFanCapacityGeometry.lean"
    repair = directory / "HexFanCapacityMixedRepair.lean"
    text = geometry.read_text()
    vertices, faces, _ = refine(*capped_antiprism(5), 2)
    sphere = native(vertices, faces)
    graph, rings = sphere["graph"], sphere["rings"]
    rows = {int(v): [int(x) for x in row.split(",")]
            for v, row in re.findall(r"\| (\d+) => ByteArray.mk #\[([^]]+)\]", text)}
    assert set(rows) == set(vertices)
    for v in vertices:
        row, ring = rows[v], rings[v]
        assert len(row) == len(ring)
        assert any(row == ring[j:] + ring[:j] for j in range(len(ring)))
    defects = {v for v in vertices if len(rings[v]) == 5}
    hexagons = set(vertices) - defects
    assert len(defects) == 12 and len(hexagons) == 30
    assert all(len(rings[v]) == 6 for v in hexagons)
    blocks = {frozenset(t) for t in faces if set(t) <= hexagons}
    encoded_blocks = text.split("def blocks", 1)[1].split("theorem blocks_clique", 1)[0]
    source_blocks = {frozenset(int(x) for x in row.split(","))
                     for row in re.findall(r"\{([0-9, ]+)\}", encoded_blocks)}
    assert blocks == source_blocks and len(blocks) == 20
    incidence = Counter(v for block in blocks for v in block)
    assert all(incidence[v] == 2 for v in hexagons)
    assert all(graph.has_edge(u, v) for block in blocks for u, v in combinations(block, 2))
    # A hexagonal fan changes parity only at the two neighbours of its root.
    assert all(len({ring[(j - 1) % 6], ring[(j + 1) % 6]} & defects) <= 1
               for h in hexagons for ring in [rings[h]] for j in range(6))
    lower, upper = len(defects), len(blocks) // 2
    assert lower == 12 and upper == 10 and lower > upper
    mixed = repair.read_text()
    def vector(name):
        match = re.search(r"def " + name + r" : Fin 12 → V := !\[([^]]+)\]", mixed)
        assert match
        return [int(x) for x in match[1].split(",")]
    hubs, roots = vector("hub"), vector("root")
    assert len(hubs) == len(set(hubs)) == len(roots) == 12
    result = verify_roots(sphere, dict(zip(hubs, roots)))
    assert result["selected_degrees"] == {5: 2, 6: 10}
    assert result["output_vertices"] == 30 and result["actual_darts_removed"] == 72
    print(json.dumps(dict(status="passed", vertices=42, pentagons=12, hexagons=30,
        clique_blocks=20, blocks_per_hexagon=2,
        required_hexagonal_fans=lower, maximum_independent_hexagonal_centres=upper,
        obstruction="All independent hexagonal fan programmes, with arbitrary roots and size",
        mixed_repair=result,
        source_sha256={p.name: hashlib.sha256(p.read_bytes()).hexdigest()
                       for p in (geometry, repair)},
        scope="One physical sphere. Mixed and non-fan polygon supply is not refuted; universal supply remains open."),
        indent=2))


if __name__ == "__main__":
    main()
