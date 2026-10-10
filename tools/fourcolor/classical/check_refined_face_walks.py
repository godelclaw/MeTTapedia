#!/usr/bin/env python3
"""Replay literal fine face walks and the complementary coarse-edge segment.

The finite controls complement the uniform Lean face theorem. They do not
establish bridgeless spherical source geometry or branched class closure.
"""

from pathlib import Path
import argparse
import hashlib
import json

from check_refined_belt_geometry import fine_flip, side_rules

if not __debug__:
    raise RuntimeError("This checker requires Python assertions.")

ROOT = Path(__file__).resolve().parents[3]
RECEIPT = Path(__file__).with_name("refined-face-walk-replay.json")


def boundary(k, panel, layer, side, segment):
    a, b = ((segment, 0), (k - 1 - segment, segment),
            (0, k - 1 - segment))[side]
    return panel, layer, 0, a, b, side


def phi(k, dart, rules):
    mate = fine_flip(k, dart, rules)
    return (*mate[:-1], (mate[-1] + 1) % 3)


def walk(k, dart, steps, rules):
    for _ in range(steps):
        dart = phi(k, dart, rules)
    return dart


def replay():
    rules = side_rules()
    records = []
    for k in range(1, 13):
        counts = {5: 0, 6: 0}
        seen = set()
        half_walks = 0
        for panel in range(5):
            for layer in range(4):
                for side in range(3):
                    offset, target, partner = rules[layer, side]
                    for segment in range(1, k):
                        dart = boundary(k, panel, layer, side, segment)
                        expected = boundary(k, (panel + offset) % 5,
                                            target, partner, k - segment)
                        assert walk(k, dart, 3, rules) == expected
                        assert walk(k, dart, 6, rules) == dart
                        assert walk(k, dart, 2, rules) != dart
                        assert walk(k, dart, 3, rules) != dart
                        half_walks += 1
                for down in range(2):
                    for a in range(k):
                        for b in range(k - a - down):
                            for side in range(3):
                                dart = (panel, layer, down, a, b, side)
                                if dart in seen:
                                    continue
                                orbit = []
                                cursor = dart
                                while cursor not in orbit:
                                    orbit.append(cursor)
                                    cursor = phi(k, cursor, rules)
                                assert cursor == dart and len(orbit) in counts
                                counts[len(orbit)] += 1
                                seen.update(orbit)
        assert len(seen) == 60 * k * k
        assert counts[5] == 12 and counts[6] == 10 * k * k - 10
        records.append({"frequency": k, "darts": len(seen),
                        "boundary_half_walks": half_walks,
                        "faces": {str(n): counts[n] for n in (5, 6)}})
    paths = [
        "tools/fourcolor/classical/check_refined_face_walks.py",
        "tools/fourcolor/classical/check_refined_belt_geometry.py",
        *["lean/mettapedia/Mettapedia/GraphTheory/FourColor/" + name + ".lean"
          for name in ("TriangularCellSubdivision", "TriangularRefinement",
                       "RefinedIcosahedralBelt", "TriangularRefinementFaces",
                       "TriangularRefinementFaceLengths", "RefinedIcosahedralFaceSupply")],
    ]
    return {"scope": "Finite literal source walks; global topology and branched closure remain open.",
            "source_sha256": {p: hashlib.sha256((ROOT / p).read_bytes()).hexdigest()
                              for p in paths}, "records": records}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    result = replay()
    if args.check:
        assert json.loads(RECEIPT.read_text()) == result, "The saved face replay differs."
    else:
        RECEIPT.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"frequencies": [1, 12],
                      "darts": sum(r["darts"] for r in result["records"]),
                      "boundary_half_walks": sum(r["boundary_half_walks"] for r in result["records"])}))
