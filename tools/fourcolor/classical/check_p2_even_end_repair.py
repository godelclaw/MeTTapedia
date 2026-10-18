#!/usr/bin/env python3
"""Replay the alternating-end construction on literal cubic incidences.

This is a bounded independent check of the graph and colouring readings.
The unbounded theorem is proved in Lean; physical supply in an arbitrary
minimum obstruction is not inferred from these finite checks.
"""
from __future__ import annotations

import argparse
from functools import lru_cache
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
HERE = Path(__file__).resolve().parent
RECEIPT = HERE / "p2-even-end-repair-measurements.json"
LEAN = Path("lean/mettapedia/Mettapedia/GraphTheory/FourColor")


@lru_cache(None)
def matchings(active: tuple[int, ...]):
    if not active:
        return ((),)
    return tuple(((active[0], active[i]),) + left + right
                 for i in range(1, len(active), 2)
                 for left in matchings(active[1:i])
                 for right in matchings(active[i + 1:]))


def patch(n: int, larger: bool):
    core = 8 if larger else 4
    width = n + 3
    edges = ([(i, (i + 1) % 8) for i in range(8)] + [(1, 5)]
             if larger else [(0, 1), (1, 2), (2, 3)])
    offset = len(edges)
    edges += [(0, core)]
    edges += [(core + i - 1, core + i) for i in range(1, n - 1)]
    edges += [(core + n - 2, 7 if larger else 0)]
    internal = len(edges)
    owners = ([2, 3, 4, 6] if larger else [2, 3, 3, 1])
    owners += list(range(core + n - 2, core - 1, -1))
    outside = core + n - 1
    edges += [(v, outside) for v in owners]
    p = lambda i: internal + i
    if larger:
        stars = [[offset, 0, 7], [0, 1, 8], [1, p(0), 2],
                 [2, p(1), 3], [3, p(2), 4], [4, 5, 8],
                 [5, p(3), 6], [6, offset + n - 1, 7]]
    else:
        stars = [[offset, 0, offset + n - 1], [0, 1, p(3)],
                 [1, p(0), 2], [2, p(1), p(2)]]
    stars += [[offset + i, offset + i + 1, p(width - 1 - i)]
              for i in range(n - 1)]
    stars += [list(range(internal + width - 1, internal - 1, -1))]
    for v, es in enumerate(stars):
        assert set(es) == {e for e, xy in enumerate(edges) if v in xy}
    seen, faces = set(), []
    for v, es in enumerate(stars):
        for e in es:
            if (v, e) in seen:
                continue
            walk, d = [], (v, e)
            while d not in seen:
                seen.add(d)
                walk.append(d)
                x, edge = d
                a, b = edges[edge]
                y = b if x == a else a
                d = (y, stars[y][(stars[y].index(edge) + 1) % len(stars[y])])
            assert d == (v, e)
            faces.append(walk)
    assert len(stars) - len(edges) + len(faces) == 2
    inner = sorted(len(f) for f in faces if all(v != outside for v, _ in f))
    assert inner == (sorted([5, 5, n + 1]) if larger else [n])
    return edges, stars[:-1], internal, inner


def proper(stars, internal, line, word):
    full = tuple(internal) + tuple(line) + tuple(word)
    assert all({full[e] for e in star} == {1, 2, 3} for star in stars)


def run():
    rows = []
    for n in range(2, 15, 2):
        old_edges, old_stars, old_count, old_faces = patch(n, False)
        new_edges, new_stars, new_count, new_faces = patch(n, True)
        initial = (3, 3, 2, 1) + (3,) * (n - 1)
        for after in (False, True):
            first, second = (1, 2) if after else (2, 1)
            line = tuple(first if i % 2 == 0 else second for i in range(n))
            proper(old_stars, (3, 2, 1), line, initial)
        partners, selections = set(), set()
        all_mates = matchings(tuple(i for i, c in enumerate(initial) if c != 2))
        for pairing in all_mates:
            mate = {p: q for e in pairing for p, q in (e, e[::-1])}
            j = mate[3]
            assert j == 1 or j >= 4 and j % 2 == 0
            selected = {1, 3} if j == 1 else set(range(3, j + 1))
            assert all((p in selected) == (mate[p] in selected) for p in mate)
            word = tuple(4 - c if p in selected else c for p, c in enumerate(initial))
            if j == 1:
                inside = (2, 1, 2, 3, 1, 2, 1, 3, 3)
                line = tuple(1 if i % 2 == 0 else 2 for i in range(n))
            else:
                inside = (3, 1, 2, 1, 3, 1, 2, 1, 2)
                threshold = n + 2 - j
                line = tuple(2 if i % 2 == 0 else 1 if i <= threshold else 3
                             for i in range(n))
            proper(new_stars, inside, line, word)
            partners.add(j)
            selections.add(tuple(sorted(selected)))
        assert len(new_stars) == len(old_stars) + 4
        rows.append(dict(reduced_end_length=n, boundary_width=n + 3,
                         smaller_vertices=len(old_stars), larger_vertices=len(new_stars),
                         smaller_internal_edges=old_count, larger_internal_edges=new_count,
                         smaller_internal_faces=old_faces, larger_internal_faces=new_faces,
                         all_noncrossing_matchings=len(all_mates),
                         possible_partners=sorted(partners), selections=len(selections),
                         all_literal_colourings_checked=True))
    paths = [LEAN / "Compositional/NoncrossingInterval.lean",
             LEAN / "CubicPathTangle.lean", LEAN / "L0EvenEndRepair.lean",
             LEAN / "L0QuadrilateralEndRepair.lean", LEAN / "L0QuadrilateralEndGeometry.lean",
             LEAN / "L0ConnectedBoundary.lean", LEAN / "L0SingleFaceEndWord.lean",
             LEAN / "L0QuadrilateralEndField.lean", LEAN / "L0QuadrilateralEndFinish.lean",
             LEAN / "OpenTanglePrimalShore.lean", LEAN / "OpenOccurrenceNoncrossing.lean"]
    return dict(schema=1, claim="bounded literal replay of an unbounded Lean repair law",
                sources={str(p): hashlib.sha256((ROOT / p).read_bytes()).hexdigest()
                         for p in paths}, rows=rows, physical_exteriors_enumerated=0,
                original_configuration_certificates_used=0,
                P2_law_proved=False, universal_progress_or_supply_proved=False,
                ambient_minimum_to_initial_word_bridge_proved=False,
                counts_changed=False)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    result = run()
    if args.check:
        assert json.loads(RECEIPT.read_text()) == result, "receipt differs"
    else:
        RECEIPT.write_text(json.dumps(result, indent=2) + "\n")
    print(f"Even end repair: {len(result['rows'])} literal patch pairs; "
          f"{sum(r['all_noncrossing_matchings'] for r in result['rows'])} joint matchings; "
          "all stars proper; no exterior census or P2 claim.")


if __name__ == "__main__":
    main()
