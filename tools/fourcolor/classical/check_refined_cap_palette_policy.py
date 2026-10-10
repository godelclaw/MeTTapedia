#!/usr/bin/env python3
"""Replay refinement colouring and the restricted terminal cap-palette policy.

The policy retains constant coarse-side colours inside each cap. The finite
row solver keeps the full joint relation between both words and every row
edge. It neither asserts terminal colourability nor tests unrestricted cap
repair. The separate Lean one-row obstruction is uniform in the frequency.
"""

from functools import lru_cache
from itertools import permutations, product
from pathlib import Path
import argparse
import hashlib
import json
import re
import sys

import check_refined_belt_geometry as cells

if not __debug__:
    raise RuntimeError("This checker requires Python assertions.")

ROOT = Path(__file__).resolve().parents[3]
LANE = ROOT / "lean/mettapedia/Mettapedia/GraphTheory/FourColor"
RECEIPT = Path(__file__).with_name("refined-cap-palette-policy-replay.json")


def native_palette():
    source = (LANE / "TriangularRefinementColouring.lean").read_text()
    entries = re.findall(
        r"\| ([0-4_]),([0-3_]) => !\[([0-2]),([0-2]),([0-2])\]", source)
    assert len(entries) == 20
    return {
        (i, layer): tuple(map(int, next(row[2:] for row in entries
            if row[0] in (str(i), "_") and row[1] in (str(layer), "_"))))
        for i in range(5) for layer in range(4)
    }


def verify_native(k, palette, rules):
    def colour(d):
        i, layer, down, _, _, side = d
        return palette[i, layer][(side - 1) % 3 if down else side]

    darts = 0
    for i, layer, down in product(range(5), range(4), range(2)):
        for a in range(k):
            for b in range(k - a - down):
                star = [(i, layer, down, a, b, s) for s in range(3)]
                assert {colour(d) for d in star} == {0, 1, 2}
                for d in star:
                    assert colour(cells.fine_flip(k, d, rules)) == colour(d)
                    darts += 1
    assert darts == 60 * k * k
    return {"frequency": k, "vertices": darts // 3, "darts": darts}


def cap_words():
    return sorted({tuple(3 - t[i - 1] - t[i] for i in range(5))
        for t in product(range(3), repeat=5)
        if all(t[i - 1] != t[i] for i in range(5))})


@lru_cache(None)
def column_relation(height, incoming, outgoing):
    states = list(product(range(3), repeat=height))
    index = {s: i for i, s in enumerate(states)}
    relation = []
    for left in states:
        destinations = set()

        def extend(row, port, right):
            if port == left[row]:
                return
            diagonal = 3 - port - left[row]
            if row == height - 1:
                if outgoing != diagonal:
                    destinations.add(index[tuple(right + [3 - outgoing - diagonal])])
            else:
                for next_port in range(3):
                    if next_port != diagonal:
                        extend(row + 1, next_port, right + [3 - next_port - diagonal])

        extend(0, incoming, [])
        relation.append(sum(1 << i for i in destinations))
    return relation


def compatible(height, k, phase, north, south):
    size = 3 ** height
    histories = [1 << i for i in range(size)]
    for c in range(5 * k):
        relation = column_relation(height, north[((c + phase) % (5 * k)) // k],
                                   south[c // k])
        for i in range(size):
            previous, current = histories[i], 0
            while previous:
                bit = previous & -previous
                previous -= bit
                current |= relation[bit.bit_length() - 1]
            histories[i] = current
        if not any(histories):
            return False
    return any(row & (1 << i) for i, row in enumerate(histories))


def replay():
    words = cap_words()
    assert len(words) == 30
    policy = []
    for k in range(2, 13):
        for height in range(1, 5):
            if height > k or (k - height) % 2:
                continue
            phase = (k - height) // 2
            witness = next(((x, y) for x in words for y in words
                if compatible(height, k, phase, x, y)), None)
            policy.append({"frequency": k, "height": height, "phase": phase,
                           "coarse_cap_pair_exists": witness is not None})
    paths = {"tools/fourcolor/classical/check_refined_cap_palette_policy.py"}
    for module in tuple(sys.modules.values()):
        filename = getattr(module, "__file__", None)
        if filename:
            path = Path(filename).resolve()
            if path.is_relative_to(ROOT / "tools/fourcolor") and path.suffix == ".py":
                paths.add(str(path.relative_to(ROOT)))
    paths.update("lean/mettapedia/Mettapedia/GraphTheory/FourColor/" + name + ".lean"
                 for name in ("RefinedIcosahedralBelt", "TriangularCellSubdivision",
                              "TriangularRefinement", "TriangularRefinementColouring",
                              "RefinedTerminalPaletteObstruction"))
    return {
        "scope": "Finite native-source colouring and restricted coarse cap-palette compatibility; no unrestricted terminal or Lean surgery bridge.",
        "source_pins": {p: hashlib.sha256((ROOT / p).read_bytes()).hexdigest()
                        for p in sorted(paths)},
        "native_source_checks": [verify_native(k, native_palette(), cells.side_rules())
                                 for k in range(1, 9)],
        "cap_words": len(words),
        "joint_coarse_pairs_per_case": len(words) ** 2,
        "terminal_policy_cases": policy,
        "uniform_one_row_result": "Every nonconstant incoming five-block palette fails when 0 < phase and phase+1 < frequency; proved separately in Lean.",
        "coverage_entries_removed": 0,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    result = replay()
    if args.check:
        assert json.loads(RECEIPT.read_text()) == result, "The saved palette receipt differs."
    else:
        RECEIPT.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"native_darts_checked": sum(r["darts"] for r in result["native_source_checks"]),
                      "terminal_policy_cases": len(result["terminal_policy_cases"])}))
