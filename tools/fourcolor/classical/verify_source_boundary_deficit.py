#!/usr/bin/env python3
"""Check the saved native stall against the source boundary colouring domain."""

import json
from pathlib import Path

from verify_three_fringe_stall import native, require, verify


def check(path):
    replay = verify(path)
    data = json.loads(path.read_text())
    rings, _, darts, _ = native(data["source_rotation"])
    core = data["core"]
    odd_boundary = [v for v in rings[core] if len(rings[v]) % 2]
    odd_exterior = [v for v in rings if v != core and len(rings[v]) % 2]
    require(len(rings[core]) == 8, "Wrong core degree")
    require(len(odd_boundary) == 3, "Wrong odd boundary count")
    require(len(odd_exterior) == 12, "Wrong exterior odd count")
    require(len(rings[core]) + len(odd_boundary) < len(odd_exterior), "No deficit")
    return {
        "verified": True,
        "native_rotation_replayed": replay["verified"],
        "vertices": len(rings),
        "darts": len(darts),
        "core_degree": len(rings[core]),
        "odd_boundary_vertices": odd_boundary,
        "odd_boundary_count": len(odd_boundary),
        "odd_outside_count": len(odd_exterior),
        "source_colouring_domain": "SourceBoundaryColouring.one_ear_core_eight",
        "scope": "Any admitted original source representation satisfying the theorem's "
                 "geometry and region-size guards has an independent complete colouring.",
        "fixture_Lean_geometry": False,
        "original_source_reachability_proved": False,
    }


if __name__ == "__main__":
    print(json.dumps(check(Path(__file__).with_name("three-fringe-stall.json")), indent=2))
