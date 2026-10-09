#!/usr/bin/env python3
"""Independently replay the literal L0 pieces and their fixed-port contract.

The program enumerates nonzero edge fields directly. Lean separately proves
the failed contract by a two-seed conservation argument. Neither computation
proves geometric occurrence supply or a universal exterior repair.
"""
from __future__ import annotations

import argparse
from itertools import permutations, product
import json
from pathlib import Path

COLOURS = {1, 2, 3}
OLD_STARS = (
    ('p0', 'e0f', 'p5'), ('e0t', 'e1f', 'p4'),
    ('e1t', 'p1', 'e2f'), ('e2t', 'p2', 'p3'),
)
NEW_STARS = (
    ('e7t', 'p0', 'e0f'), ('e0t', 'e1f', 'e8f'),
    ('e1t', 'p1', 'e2f'), ('e2t', 'p2', 'e3f'),
    ('e3t', 'p3', 'e4f'), ('e4t', 'e5f', 'e8t'),
    ('e5t', 'p4', 'e6f'), ('e6t', 'p5', 'e7f'),
)


def geometry(stars):
    rotation = {d: star[(i+1) % 3] for star in stars for i, d in enumerate(star)}
    assert len(rotation) == 3*len(stars)
    def flip(d):
        return d if d[0] == 'p' else d[:-1]+('t' if d[-1] == 'f' else 'f')
    face = {d: rotation[flip(d)] for d in rotation}
    unseen = set(face)
    cycles = []
    while unseen:
        start = min(unseen)
        cycle = []
        d = start
        while d not in cycle:
            cycle.append(d)
            unseen.remove(d)
            d = face[d]
        assert d == start
        cycles.append(cycle)
    returns = []
    for i in range(6):
        d = face[f'p{i}']
        while d[0] != 'p':
            d = face[d]
        returns.append(int(d[1:]))
    assert returns == [1, 2, 3, 4, 5, 0]
    return {'vertices': len(stars), 'internal_edges': (len(rotation)-6)//2,
            'face_cycle_lengths': sorted(map(len, cycles)), 'ordered_return': returns}


def words():
    old = set()
    new = set()
    for a, b, c in product(COLOURS, repeat=3):
        if a == b or b == c:
            continue
        for p0, p5 in permutations(COLOURS-{a}):
            for p2, p3 in permutations(COLOURS-{c}):
                old.add((p0, (COLOURS-{b,c}).pop(), p2, p3,
                         (COLOURS-{a,b}).pop(), p5))
    for es in product(COLOURS, repeat=9):
        rim = es[:8]
        chord = es[8]
        if len({rim[0], rim[1], chord}) != 3 or len({rim[4], rim[5], chord}) != 3:
            continue
        word = []
        for v in (0, 2, 3, 4, 6, 7):
            if rim[(v-1) % 8] == rim[v]:
                break
            word.append((COLOURS-{rim[(v-1) % 8], rim[v]}).pop())
        else:
            new.add(tuple(word))
    return old, new


def replay():
    old, new = words()
    failed = (1, 1, 1, 2, 1, 2)
    joint = {(a, b, b, a, b, b) for a in COLOURS for b in COLOURS if a != b}
    assert len(old) == 48 and len(new) == 75
    assert failed in old and failed not in new
    assert old & new == joint
    old_geometry, new_geometry = geometry(OLD_STARS), geometry(NEW_STARS)
    for g in (old_geometry, new_geometry):
        assert 2*g['vertices']-2*g['internal_edges']+2*len(g['face_cycle_lengths']) == 4
    return {
        'scope': 'Independent finite program replay; universal repair and occurrence supply are not proved.',
        'old_geometry': old_geometry, 'new_geometry': new_geometry,
        'old_boundary_words': len(old), 'new_boundary_words': len(new),
        'old_words_without_fixed_port_extension': len(old-new),
        'common_boundary_words': len(joint), 'failed_word': list(failed),
        'joint_pattern': 'a,b,b,a,b,b with distinct nonzero a,b',
        'lean_failure_check': 'Two shared Tait-group seeds, sixteen pairs; no bulk boundary table.',
        'credit': 'Hasheminezhad, Fleischner and McKay (2008); Brinkmann, Goedgebeur and McKay, arXiv:1207.7010v2, Figures 1 and 2.',
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    result = replay()
    receipt = Path(__file__).with_name('fullerene-l0-contract-replay.json')
    if args.check:
        assert result == json.loads(receipt.read_text())
        print('L0 contract: literal stars, ordered returns, fixed-port obstruction and joint pattern passed.')
    else:
        print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
