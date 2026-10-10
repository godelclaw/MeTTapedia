"""Compare literal fine-cell coordinates with the Goldberg source controls.

This is a finite representation check, separate from the uniform Lean row
recognition theorem. It checks every vertex, side mate and cyclic star for
the stated parameters. It does not certify branched surgery or continued
reduction supply.
"""

from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import sys

if not __debug__:
    raise SystemExit("Run without optimization; the geometry assertions must be enabled.")

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "tools/fourcolor"))

from v24_goldberg import ICOSAHEDRON_FACES, geodesic_triangulation
from diamond_supply_probe import control

LANE = ROOT / "lean/mettapedia/Mettapedia/GraphTheory/FourColor"
RECEIPT = Path(__file__).with_name("refined-belt-geometry-replay.json")


def side_rules() -> dict[tuple[int, int], tuple[int, int, int]]:
    source = (LANE / "RefinedIcosahedralBelt.lean").read_text()
    matches = re.findall(
        r"\| (\d|_),(\d|_) => \(\(i([+-]1)?,(\d)\),(\d)\)", source
    )
    assert len(matches) == 12
    rules = {}
    for layer, side, offset, target, partner in matches:
        key = (3, 2) if layer == "_" else (int(layer), int(side))
        rules[key] = (int(offset or "0"), int(target), int(partner))
    assert len(rules) == 12
    return rules


def coarse_face(panel: int, layer: int) -> tuple[int, int, int]:
    upper = (1, 2, 6, 5, 7)
    lower = (8, 4, 10, 11, 3)
    following = (panel + 1) % 5
    return (
        (0, upper[panel], upper[following]),
        (upper[panel], lower[panel], upper[following]),
        (upper[following], lower[panel], lower[following]),
        (9, lower[following], lower[panel]),
    )[layer]


def fine_flip(k: int, q: tuple[int, int, int, int, int, int], rules):
    panel, layer, down, a, b, side = q
    boundary = not down and (
        (side == 0 and b == 0)
        or (side == 1 and a + b + 1 == k)
        or (side == 2 and a == 0)
    )
    if boundary:
        segment = a if side == 0 else b if side == 1 else k - 1 - b
        offset, target, partner = rules[layer, side]
        t = k - 1 - segment
        u, v = ((t, 0), (k - 1 - t, t), (0, k - 1 - t))[partner]
        return ((panel + offset) % 5, target, 0, u, v, partner)
    if down:
        u, v, partner = ((a + 1, b, 2), (a, b + 1, 0), (a, b, 1))[side]
        return (panel, layer, 0, u, v, partner)
    u, v, partner = ((a, b - 1, 1), (a, b, 2), (a - 1, b, 0))[side]
    return (panel, layer, 1, u, v, partner)


def point_ids(k: int):
    ids = {}
    for left, middle, right in ICOSAHEDRON_FACES:
        for a in range(k + 1):
            for b in range(k + 1 - a):
                key = tuple(sorted((v, w) for v, w in
                    ((left, k - a - b), (middle, a), (right, b)) if w))
                if key not in ids:
                    ids[key] = len(ids)
    return ids


def verify(k: int, rules):
    points = point_ids(k)
    triangles, _, _ = geodesic_triangulation(k)
    source_id = {t: i for i, t in enumerate(triangles)}
    correspondence = {}
    for panel in range(5):
        for layer in range(4):
            face = coarse_face(panel, layer)
            for down in range(2):
                for a in range(k):
                    for b in range(k - a - down):
                        local = ((a, b), (a + 1, b), (a, b + 1)) if not down else (
                            (a + 1, b), (a + 1, b + 1), (a, b + 1))
                        corners = []
                        for u, v in local:
                            key = tuple(sorted((x, w) for x, w in
                                zip(face, (k - u - v, u, v)) if w))
                            corners.append(points[key])
                        correspondence[panel, layer, down, a, b] = source_id[tuple(sorted(corners))]
    assert len(correspondence) == 20 * k * k
    assert set(correspondence.values()) == set(range(len(triangles)))
    source = control(k)
    rotations = [list(map(int, star.split(","))) for star in source["rotation"].split(";")]
    orientation = Counter()
    darts = []
    for vertex, source_vertex in correspondence.items():
        neighbors = []
        for side in range(3):
            q = (*vertex, side)
            mate = fine_flip(k, q, rules)
            assert fine_flip(k, mate, rules) == q
            target = correspondence[mate[:-1]]
            assert target != source_vertex
            neighbors.append(target)
            darts.append([source_vertex, side, target, mate[-1]])
        star = rotations[source_vertex]
        assert set(neighbors) == set(star)
        forward = any(neighbors == star[j:] + star[:j] for j in range(3))
        backward = any(neighbors == star[::-1][j:] + star[::-1][:j] for j in range(3))
        assert forward != backward
        orientation["same" if forward else "reflected"] += 1
    assert len(orientation) == 1
    return {
        "frequency": k,
        "vertices_checked": len(correspondence),
        "darts_checked": len(darts),
        "complete_adjacency": True,
        "cyclic_order": dict(orientation),
        "dart_correspondence_sha256": hashlib.sha256(
            json.dumps(darts, separators=(",", ":")).encode()).hexdigest(),
    }


def replay():
    paths = [
        "tools/fourcolor/v24_goldberg.py",
        "tools/fourcolor/classical/diamond_supply_probe.py",
        "tools/fourcolor/classical/check_refined_belt_geometry.py",
        *["lean/mettapedia/Mettapedia/GraphTheory/FourColor/" + module + ".lean" for module in (
            "TriangularCellSubdivision", "TriangularRefinement",
            "RefinedIcosahedralBelt", "RefinedIcosahedralRow", "RefinedIcosahedralSeam")],
    ]
    for module in tuple(sys.modules.values()):
        filename = getattr(module, "__file__", None)
        if filename:
            path = Path(filename).resolve()
            if path.is_relative_to(ROOT / "tools/fourcolor") and path.suffix == ".py":
                paths.append(str(path.relative_to(ROOT)))
    paths = sorted(set(paths))
    return {
        "scope": "Finite complete source correspondence; uniform occurrence recognition is a separate Lean theorem. No branched or successor-class bridge claimed.",
        "source_pins": {p: hashlib.sha256((ROOT / p).read_bytes()).hexdigest() for p in paths},
        "records": [verify(k, side_rules()) for k in range(1, 5)],
        "catalogue_entries_removed": 0,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    result = replay()
    if args.check:
        assert json.loads(RECEIPT.read_text()) == result, "The saved geometry receipt differs."
    else:
        RECEIPT.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result["records"]))
