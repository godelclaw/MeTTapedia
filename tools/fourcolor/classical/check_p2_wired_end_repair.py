#!/usr/bin/env python3
"""Replay one literal planar end repair with an actual retained wire.

The fixture tests shared edge values and physical exterior components.
It is not an admitted minimal-counterexample fixture or a class census.
The unbounded repair theorem and its hypotheses are checked in Lean.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path

from check_p2_even_end_repair import patch

ROOT = Path(__file__).resolve().parents[3]
RECEIPT = Path(__file__).with_name("p2-wired-end-repair-measurements.json")
N = 14
WIDTH = N + 3
WIRE = (4, 11)
PAIRS = ((0, 1), (5, 6), (7, 8), (9, 10), (12, 13), (14, 15))
INITIAL = (3, 3, 2, 1) + (3,) * (N - 1)


def build(larger):
    old_edges, old_stars, count, _ = patch(N, larger)
    edges = list(old_edges[:count])
    owner = [old_edges[count + p][0] for p in range(WIDTH)]
    ports = {}
    colours = {}
    extra_stars = []

    def edge(a, b, colour=None):
        i = len(edges)
        edges.append((a, b))
        if colour is not None:
            colours[i] = colour
        return i

    wire = edge(owner[WIRE[0]], owner[WIRE[1]], 3)
    ports[WIRE[0]] = ports[WIRE[1]] = wire
    first_outside = len(old_stars)
    centre = first_outside
    for p in (2, 3, 16):
        ports[p] = edge(owner[p], centre, INITIAL[p])
    extra_stars.append([ports[2], ports[16], ports[3]])
    for j, (p, q) in enumerate(PAIRS):
        a, b, c, d = [first_outside + 1 + 4*j + i for i in range(4)]
        ports[p] = edge(owner[p], a, 3)
        ports[q] = edge(owner[q], b, 3)
        ac, ad, bc, bd, cd = (edge(a, c, 1), edge(a, d, 2),
                            edge(b, c, 2), edge(b, d, 1), edge(c, d, 3))
        extra_stars += [[ports[p], ad, ac], [ports[q], bc, bd],
                        [ac, cd, bc], [ad, bd, cd]]
    stars = [[ports[e-count] if e >= count else e for e in star]
             for star in old_stars] + extra_stars
    assert set(ports) == set(range(WIDTH))
    assert len(set(map(frozenset, edges))) == len(edges)
    assert all(a != b for a, b in edges)
    assert all(set(star) == {e for e, xy in enumerate(edges) if v in xy}
               and len(star) == 3 for v, star in enumerate(stars))
    return edges, stars, count, ports, owner, first_outside, wire, colours


def faces(edges, stars):
    face = {}
    lengths = []
    for v, es in enumerate(stars):
        for e in es:
            if (v, e) in face:
                continue
            start = at = (v, e)
            length = 0
            while at not in face:
                face[at] = len(lengths)
                length += 1
                x, edge = at
                a, b = edges[edge]
                y = a if x == b else b
                assert x in (a, b)
                at = y, stars[y][(stars[y].index(edge) + 1) % 3]
            assert at == start
            lengths.append(length)
    assert len(stars) - len(edges) + len(lengths) == 2
    return face, lengths


def connected(edges, stars, omitted=None):
    stack, seen = [0], set()
    while stack:
        v = stack.pop()
        if v not in seen:
            seen.add(v)
            for e in stars[v]:
                if e != omitted:
                    a, b = edges[e]
                    stack.append(b if a == v else a)
    return len(seen) == len(stars)


def outside_components(edges, stars, first, colours):
    active = {e for v in range(first, len(stars)) for e in stars[v]
              if colours[e] in (1, 3)}
    neighbours = {e: set() for e in active}
    for star in stars[first:]:
        pair = [e for e in star if e in active]
        assert len(pair) == 2
        neighbours[pair[0]].add(pair[1])
        neighbours[pair[1]].add(pair[0])
    component = {}
    members = []
    for e in sorted(active):
        if e in component:
            continue
        stack, seen = [e], set()
        while stack:
            a = stack.pop()
            if a not in seen:
                seen.add(a)
                stack.extend(neighbours[a] - seen)
        for a in seen:
            component[a] = len(members)
        members.append(seen)
    return component, members


def run():
    reports = []
    outside_signatures = []
    for larger in (False, True):
        edges, stars, count, ports, owner, first, wire, colours = build(larger)
        face, lengths = faces(edges, stars)
        assert connected(edges, stars)
        assert all(connected(edges, stars, e) for e in range(len(edges)))
        outside_signatures.append(sorted(
            (a-first, b-first, colours[e]) for e, (a, b) in enumerate(edges)
            if a >= first and b >= first) +
            sorted((p, next(v-first for v in edges[e] if v >= first), colours[e])
                   for p, e in ports.items() if p not in WIRE))
        for p in range(WIDTH):
            e = ports[p]
            a, b = edges[e]
            opposite = b if owner[p] == a else a
            assert face[opposite, e] == face[owner[(p+1) % WIDTH], ports[(p+1) % WIDTH]]
        component, members = outside_components(edges, stars, first, colours)
        mate = {2: 2, WIRE[0]: WIRE[1], WIRE[1]: WIRE[0]}
        for p in range(WIDTH):
            if p not in mate:
                choices = [q for q in range(WIDTH) if q != p and q not in WIRE
                           and INITIAL[q] != 2 and component[ports[q]] == component[ports[p]]]
                assert len(choices) == 1
                mate[p] = choices[0]
        assert all(mate[mate[p]] == p for p in mate)
        assert all(not (a < b < mate[a] < mate[b] or b < a < mate[b] < mate[a])
                   for a in mate for b in mate)
        j = mate[3]
        selected = {1, 3} if j == 1 else set(range(3, j+1))
        assert all((p in selected) == (mate[p] in selected) for p in mate)
        assert (WIRE[0] in selected) == (WIRE[1] in selected)
        if larger:
            chosen = {component[ports[p]] for p in selected if p not in WIRE and INITIAL[p] != 2}
            for index in chosen:
                for e in members[index]:
                    colours[e] = 4-colours[e]
            if WIRE[0] in selected:
                colours[wire] = 4-colours[wire]
            internal = (3, 1, 2, 1, 3, 1, 2, 1, 2)
            line = tuple(2 if i % 2 == 0 else 1 if i <= N+2-j else 3 for i in range(N))
        else:
            chosen = set()
            internal = (3, 2, 1)
            line = tuple(2 if i % 2 == 0 else 1 for i in range(N))
        for e, colour in enumerate(internal + line):
            assert e < count
            colours[e] = colour
        assert len(colours) == len(edges)
        assert all({colours[e] for e in star} == {1, 2, 3} for star in stars)
        reports.append(dict(larger=larger, vertices=len(stars), edges=len(edges),
                            face_lengths=dict(sorted(Counter(lengths).items())),
                            boundary_width=WIDTH, wire=list(WIRE),
                            wire_colour=colours[wire], red_purple_mate_three=j,
                            actual_exterior_components=len(members), switched_components=len(chosen),
                            all_cubic_stars_proper=True, endpoint_simple=True,
                            connected=True, bridgeless=True, spherical_rotation=True,
                            opposite_face_return_checked=True))
    assert reports[1]["vertices"] == reports[0]["vertices"] + 4
    assert outside_signatures[0] == outside_signatures[1]
    paths = [Path("lean/mettapedia/Mettapedia/GraphTheory/FourColor") / (s+".lean")
             for s in ["PortTangleWireClosure", "L0WiredEvenEndRepair",
                       "PartialOpenFaceReturn", "PortFaceReturnSeparation",
                       "JointWireMatchingObstruction", "PortRoutedMatching",
                       "PartialOpenTangleOccurrence", "PartialOpenTanglePrimalFrame",
                       "PartialPortRouteGeometry", "PartialPortKempeMatching",
                       "PartialPortKempeRoutes", "OpenOccurrenceNoncrossing"]]
    return dict(schema=1, claim="one literal wired patch pair with shared actual exterior components",
                sources={str(p): hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in paths},
                patches=reports, strict_vertex_difference=4, wire_endpoints_updated_together=True,
                same_complete_starting_exterior_checked=True,
                exterior_class_censuses=0, minimal_counterexample_admission_claimed=False,
                universal_P2_claimed=False)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    result = run()
    if args.check:
        assert json.loads(RECEIPT.read_text()) == json.loads(json.dumps(result)), "receipt differs"
    else:
        RECEIPT.write_text(json.dumps(result, indent=2)+"\n")
    print("Wired end: one spherical simple patch pair; shared wire and actual components; "
          "all original/larger cubic stars proper; no counterexample-class claim.")


if __name__ == "__main__":
    main()
