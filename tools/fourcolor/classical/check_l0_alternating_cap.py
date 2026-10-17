#!/usr/bin/env python3
"""Independently replay the alternating wired-cap closing certificate.

This checks the literal local rotation and the finite observation policy.
It does not certify ambient native admission or universal occurrence.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
from functools import reduce
from operator import xor
from pathlib import Path

from check_l0_two_phase_selection import ready


ROOT = Path(__file__).resolve().parents[3]
DATA = ROOT / "lean/mettapedia/Mettapedia/GraphTheory/FourColor/L0WiredCapData.lean"
RECEIPT = Path(__file__).with_name("l0-alternating-cap-check.json")
STARS = [(0, 1, 2), (0, 3, 4), (3, 5, 6), (1, 7, 8),
         (8, 9, 10), (9, 11, 12), (2, 11, 13)]
SEAMS = [(13, 14), (12, 15), (6, 19), (4, 20)]
PAIRS = [(0, 1), (0, 2), (1, 2)]
GAUGES = [(0, 1, 2), (0, 2, 1), (1, 0, 2),
          (1, 2, 0), (2, 0, 1), (2, 1, 0)]
NATIVE = [7, 10, 16, 17, 18, 5]


def noncrossing_partial(points):
    """All noncrossing involutions, including inactive fixed points."""
    if not points:
        yield {}
        return
    first, *tail = points
    for matching in noncrossing_partial(tail):
        yield {first: first, **matching}
    for i, other in enumerate(tail):
        for left in noncrossing_partial(tail[:i]):
            for right in noncrossing_partial(tail[i + 1:]):
                yield {first: other, other: first, **left, **right}


def diagram():
    rotation = {}
    for v in range(8):
        rotation[v] = [(v - 1) % 8, (v + 1) % 8, 100 + v]
    rotation[0] = [7, 4, 1]
    rotation[4] = [3, 0, 5]
    rotation[3] = [2, 4, 8]
    rotation[5] = [4, 6, 9]
    rotation[8] = [104, 3, 9]
    rotation[9] = [8, 5, 10]
    rotation[10] = [9, 112, 113]
    for v, neighbours in tuple(rotation.items()):
        for w in neighbours:
            if w >= 100:
                rotation[w] = [v]
    unseen = {(v, w) for v, neighbours in rotation.items() for w in neighbours}
    faces = []
    while unseen:
        first = min(unseen)
        face, current = [], first
        while current not in face:
            face.append(current)
            v, w = current
            current = (w, rotation[w][(rotation[w].index(v) + 1) % len(rotation[w])])
        assert current == first
        unseen.difference_update(face)
        faces.append(face)
    inner = [face for face in faces if all(a < 100 and b < 100 for a, b in face)]
    assert sorted(map(len, inner)) == [5, 5, 5]
    outer = next(face for face in faces if any(b >= 100 for _, b in face))
    ports = [(a, b) for a, b in outer if b >= 100]
    expected = [(7, 107), (6, 106), (10, 112), (10, 113),
                (8, 104), (2, 102), (1, 101)]
    first = ports.index(expected[0])
    assert ports[first:] + ports[:first] == expected
    return {"inner_face_lengths": [5, 5, 5],
            "ordered_outside_ports": [list(port) for port in expected]}


def replay():
    source = DATA.read_text()
    arrays = {name: list(map(int, values.split(","))) for name, values in
              re.findall(r"def (\w+) : ByteArray := ⟨#\[([0-9,]+)\]⟩", source)}
    count = len(arrays["profileRankData"])
    assert count == 36
    observations = [arrays["profileData"][21 * i:21 * (i + 1)] for i in range(count)]
    ranks = arrays["profileRankData"]
    matchings = [tuple(m[p] for p in range(7))
                 for m in noncrossing_partial(list(range(7)))]
    assert len(set(matchings)) == 127
    move_count = matching_count = terminal_count = 0
    for s, observation in enumerate(observations):
        assert len(observation) == 21 and set(observation) <= {0, 1, 2}
        assert all({observation[e] for e in star} == {0, 1, 2} for star in STARS)
        assert all(observation[a] == observation[b] for a, b in SEAMS)
        assert reduce(xor, (c + 1 for c in observation[14:]), 0) == 0
        if ranks[s] == 0:
            assert ready(tuple(observation[i] + 1 for i in NATIVE))
            terminal_count += 1
            continue
        row = arrays["profileRowData"][s]
        pair = PAIRS[arrays["movePairData"][row]]
        inactive = arrays["inactivePortData"][s]
        assert observation[14 + inactive] not in pair
        selections = []
        for j in range(5):
            offset = 5 * row + j
            selected = arrays["selectionBitData"][21 * offset:21 * (offset + 1)]
            target = arrays["targetData"][offset]
            gauge = GAUGES[arrays["gaugeData"][offset]]
            assert len(selected) == 21 and set(selected) <= {0, 1}
            assert all(not selected[i] or observation[i] in pair for i in range(21))
            for star in STARS:
                active = [i for i in star if observation[i] in pair]
                assert len(active) == 2
                assert selected[active[0]] == selected[active[1]]
            assert all(selected[a] == selected[b] for a, b in SEAMS)
            following = [sum(pair) - c if selected[i] else c
                         for i, c in enumerate(observation)]
            assert following == [gauge[c] for c in observations[target]]
            assert ranks[target] < ranks[s]
            selections.append(selected)
            move_count += 1
        for matching in matchings:
            if not all((matching[p] != p) == (observation[14 + p] in pair) for p in range(7)):
                continue
            matching_count += 1
            assert any(all(selected[14 + p] == selected[14 + matching[p]] for p in range(7))
                       for selected in selections)
    known = [0, 2, 1, 1, 2, 0, 2, 1, 0, 1, 2, 0, 2, 2]
    for k, free in enumerate([(2, 1, 0), (1, 2, 0)]):
        s = arrays["initialProfileData"][k]
        expected = known + [known[13], known[12], *free, known[6], known[4]]
        assert expected == [GAUGES[1][c] for c in observations[s]]
    return {
        "scope": "Local diagram and joint closing policy; ambient native admission and coverage are separate.",
        "data_sha256": hashlib.sha256(DATA.read_bytes()).hexdigest(),
        "data_source_bytes": DATA.stat().st_size,
        "profiles": count,
        "starting_profiles": len(arrays["initialProfileData"]),
        "terminal_profiles": terminal_count,
        "checked_move_records": move_count,
        "checked_active_matching_cases": matching_count,
        "maximum_finite_layer": max(ranks),
        "complete_four_colour_theorem_used": False,
        "diagram": diagram(),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare the independent replay receipt")
    args = parser.parse_args()
    result = replay()
    if args.check:
        assert json.loads(RECEIPT.read_text()) == result
    else:
        RECEIPT.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
