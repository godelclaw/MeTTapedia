#!/usr/bin/env python3
"""Replay one obstruction to automatic pairing after joint ear deletion.

This checks actual source faces, rotations, degrees and strict dart loss.
It makes no claim about original five/six source reachability or colouring.
"""
from itertools import combinations
import json
from pathlib import Path

from check_supplied_fan_geometry import native


def model(faces):
    return native(sorted({v for f in faces for v in f}), faces)


def main():
    path = Path(__file__).with_name('mixed-wheel-supply-obstruction.json')
    fixture = json.loads(path.read_text())
    faces = [tuple(f) for f in fixture['faces']]
    source = model(faces)
    G = source['graph']; core = fixture['core']; ears = set(fixture['ears'])
    assert len(G) == 27 and len(source['source']) == 150
    assert G.degree(core) == 10
    assert ears == {v for v in G if v != core and G.degree(v) == 3}
    assert len(ears) == 2
    assert all(G.degree(v) in (3, 5, 6) for v in G if v != core)
    assert sum(G.degree(v) % 2 for v in G if v != core) == 12
    assert all(G.degree(v) >= 5 for v in G if v != core and v not in G[core])
    assert all(core in G[e] and all(G.degree(v) == 6 for v in G[e] if v != core)
               for e in ears)
    assert all(not ((set(G[a]) & set(G[b]))-{core}) for a, b in combinations(ears, 2))
    rim = source['rings'][core]
    assert all(not (rim[i] in ears and rim[(i+2) % len(rim)] in ears)
               for i in range(len(rim)))
    # All scalar conditions of the sparse saturated residual hold.
    assert 1 <= len(ears) <= 5
    assert len(ears)+7 <= 12 and G.degree(core) == 2*len(ears)+6 <= 16
    assert 12 != len(ears)+6
    kept_faces = [f for f in faces if not ears.intersection(f)]
    for e in sorted(ears):
        kept_faces.append(tuple(reversed(source['rings'][e])))
    target = model(kept_faces)
    H = target['graph']
    assert set(H) == set(G)-ears
    assert len(source['source'])-len(target['source']) == 6*len(ears)
    assert H.degree(core) == 8
    assert all(H.degree(v) in (5, 6) for v in H if v != core)
    five_positions = [i for i, v in enumerate(target['rings'][core]) if H.degree(v) == 5]
    assert len(five_positions) == 5
    # Exhaust the eight cyclic positions, not a class of outside graphs.
    valid_pairings = 0
    for bits in range(1 << 8):
        pairs = {i for i in range(8) if bits & (1 << i)}
        if any((i+1) % 8 in pairs for i in pairs):
            continue
        covered = pairs | {(i+1) % 8 for i in pairs}
        assert len(covered) == 2*len(pairs)
        if covered == set(five_positions):
            valid_pairings += 1
    assert valid_pairings == 0
    # The unmatched part supplies the complete existing diamond geometry.
    diamond = fixture['diamond']
    a, b = diamond['centres']; lower, upper = diamond['tips']
    border = diamond['ordered_boundary']
    assert len(set(border)) == 8
    assert all(v not in border for v in (a, b, lower, upper))
    assert H.has_edge(a, b) and not H.has_edge(lower, upper)
    assert H.degree(a) == H.degree(b) == 6
    assert H.degree(lower) == H.degree(upper) == 5
    expected = {a: {border[i] for i in (0, 1, 2)} | {b, lower, upper},
                lower: {border[i] for i in (2, 3, 4)} | {a, b},
                b: {border[i] for i in (4, 5, 6)} | {a, lower, upper},
                upper: {border[i] for i in (6, 7, 0)} | {a, b}}
    assert all(set(H[v]) == neighbours for v, neighbours in expected.items())
    assert all(H.has_edge(border[i], border[(i+1) % 8]) for i in range(8))
    print(json.dumps(dict(status='passed', source_vertices=len(G), source_darts=150,
                          native_core_degree=10, isolated_ears=2, odd_outside=12,
                          actual_ear_dart_drop=12, post_ear_core_degree=8,
                          degree_five_rim_positions=5, compatible_pairings=0,
                          exact_eight_port_diamond=True,
                          original_source_reachability_proved=False,
                          colourability_refuted=False), sort_keys=True))


if __name__ == '__main__':
    main()
