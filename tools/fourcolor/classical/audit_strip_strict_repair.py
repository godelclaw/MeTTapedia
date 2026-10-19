#!/usr/bin/env python3
"""Replay one strict strip obstruction and its successful partial repair.

No colouring search or Kempe-class enumeration is performed. Six connected
walks certify whole-source palette rigidity; one saturated component supplies
the retained partial history. The checker also verifies both embedded strip
occurrences against the separately obtained, pinned RSST configurations.

The strip mathematics is due to Robertson, Sanders, Seymour and Thomas;
Gonthier and Werner; and Chris Emery's Lean port. This is an obstruction to
whole-source witness transport, not to strip reducibility. The short-cycle
checks are program evidence; planarity, degrees, strict descent, the history
obstruction and the successful partial reconstruction are also proved in Lean.
"""

import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path

from audit_capped_triangle_strip import ROOT, geometry, map_iso, proper
from configuration_map_isomorphism import EXPECTED_HASHES, records

if not __debug__:
    raise SystemExit('Run without Python optimization: assertions are audit checks.')

LEAN = Path('lean/fourcolor-classical/MettapediaFourColor/TriangleStripStrictRepair.lean')


def components(adjacency, vertices):
    remaining = set(vertices)
    result = []
    while remaining:
        seen = {min(remaining)}
        todo = list(seen)
        while todo:
            for v in adjacency[todo.pop()] & remaining:
                if v not in seen:
                    seen.add(v)
                    todo.append(v)
        remaining -= seen
        result.append(seen)
    return sorted(result, key=lambda part: (len(part), sorted(part)))


def rotations_checked(stars):
    adjacency = {i: set(ns) for i, ns in enumerate(stars)}
    assert all(v not in ns and len(ns) == len(stars[v]) for v, ns in adjacency.items())
    assert all(v in adjacency[w] for v, ns in adjacency.items() for w in ns)
    assert len(components(adjacency, adjacency)) == 1
    darts = {(v, w) for v, ns in adjacency.items() for w in ns}
    unseen = set(darts)
    faces = []
    while unseen:
        first = min(unseen)
        dart = first
        face = []
        while dart in unseen:
            unseen.remove(dart)
            v, w = dart
            face.append(v)
            ns = stars[w]
            dart = w, ns[(ns.index(v) + 1) % len(ns)]
        assert dart == first and len(face) == 3
        faces.append(face)
    assert len(adjacency) - len(darts) // 2 + len(faces) == 2
    return adjacency


def short_cycles(adjacency):
    result = set()
    for length in range(3, 6):
        def extend(path):
            if len(path) == length:
                if path[0] in adjacency[path[-1]]:
                    result.add(min(tuple(path), (path[0], *path[:0:-1])))
                return
            for w in adjacency[path[-1]]:
                if w > path[0] and w not in path:
                    extend(path + [w])
        for v in adjacency:
            extend([v])
    return result


def walk_checked(adjacency, walk):
    return bool(walk) and all(v in adjacency[u] for u, v in zip(walk, walk[1:]))


def occurrence_checked(canonical, stars, mapping):
    adjacency = {i: set(ns) for i, ns in enumerate(stars)}
    assert len(set(mapping)) == len(mapping) == len(canonical['adjacency'])
    assert all({mapping[w] for w in ns} <= adjacency[mapping[v]]
               for v, ns in canonical['adjacency'].items())
    signs = {1, -1}
    for v in canonical['core']:
        image = [mapping[w] for w in canonical['stars'][v]]
        target = stars[mapping[v]]
        assert set(image) == set(target)
        signs &= {sign for sign in (1, -1) if any(
            all(image[i] == target[(offset + sign*i) % len(target)]
                for i in range(len(image))) for offset in range(len(target)))}
    assert signs
    # Complete stars determine every facial triangle incident to the core.
    # Their exposed edges must be exactly the ordered, injective outer ring.
    faces = set()
    for v in canonical['core']:
        center = mapping[v]
        ns = stars[center]
        faces.update(frozenset((center, w, ns[(i+1) % len(ns)]))
                     for i, w in enumerate(ns))
    assert faces == {frozenset(mapping[v] for v in face)
                     for face in canonical['faces'][:-1]}
    incidences = Counter(frozenset((u, v)) for face in faces
                        for u, v in combinations(face, 2))
    ring = [mapping[v] for v in canonical['ring']]
    assert {edge for edge, count in incidences.items() if count == 1} == {
        frozenset((u, v)) for u, v in zip(ring, ring[1:] + ring[:1])}


def replay(configurations, receipt):
    payload = json.loads(receipt.read_text())
    x = payload['fixture']
    lean = (ROOT / LEAN).read_text()
    assert sha256(lean.encode()).hexdigest() == payload['lean_source_sha256']
    compact = ''.join(lean.split())
    array = lambda values: '![' + ','.join(map(str, values)) + ']'
    rows = lambda values: '![' + ','.join('[' + ','.join(map(str, ns)) + ']'
                                        for ns in values) + ']'
    colours = lambda values: '![' + ','.join('c' + str(c) for c in values) + ']'
    for values in (x['source_stars'], x['target_stars'], x['chains']):
        assert rows(values) in compact
    for key in ('include', 'keep', 'parent_core', 'target_core'):
        assert array(x[key]) in compact
    for key in ('source_colours', 'partial_initial', 'partial_result', 'restored'):
        assert colours(x[key]) in compact

    source = rotations_checked(x['source_stars'])
    target = rotations_checked(x['target_stars'])
    assert len(source) == 33 < 34 == len(target)
    assert Counter(map(len, target.values())) == {5: 12, 6: 22}
    embed = x['include']
    assert embed == [v for v in range(34) if v != x['removed']]
    auxiliary = {frozenset(edge) for edge in x['auxiliary']}
    for u in source:
        for v in source:
            assert (v in source[u]) == (embed[v] in target[embed[u]] or
                                       frozenset((embed[u], embed[v])) in auxiliary)
    hole = target[x['removed']]
    assert hole == {22, 0, 20, 32, 33}
    for key, adjacency, degrees in [('parent_core', source, [5, 6, 6, 5]),
                                     ('target_core', target, [5, 6, 6, 6, 5])]:
        path = x[key]
        assert [len(adjacency[v]) for v in path] == degrees
        assert all((w in adjacency[v]) == (i != j and abs(i-j) <= 2)
                   for i, v in enumerate(path) for j, w in enumerate(path))

    raw = configurations.read_bytes()
    assert sha256(raw).hexdigest() == EXPECTED_HASHES['configurations']
    catalogue = records(raw.decode())
    for turns, number, stars, key in [('', 4, x['source_stars'], 'source_map'),
                                     ('L', 7, x['target_stars'], 'target_map')]:
        canonical = geometry(turns)
        assert map_iso(canonical, catalogue[number-1]) is not None
        occurrence_checked(canonical, stars, x[key])

    initial = x['source_colours']
    assert proper(source, initial)
    assert {initial[embed.index(v)] for v in hole} == set(range(4))
    for pair, walk in zip(combinations(range(4), 2), x['chains'], strict=True):
        assert walk_checked(source, walk)
        assert set(walk) == {v for v, c in enumerate(initial) if c in pair}

    keep = x['keep']
    assert keep == [v for v in range(34) if v not in (x['removed'], x['cap'])]
    position = {v: i for i, v in enumerate(keep)}
    partial = {i: {position[w] for w in target[v] if w in position}
               for i, v in enumerate(keep)}
    old = x['partial_initial']
    assert old == [initial[embed.index(v)] for v in keep]
    assert proper(partial, old)
    pair = x['switch_pair']
    walk = x['switch_walk']
    assert x['switch_root'] in walk and walk_checked(partial, walk)
    assert all(old[v] in pair for v in walk)
    assert all(w in walk for v in walk for w in partial[v] if old[w] in pair)
    new = [sum(pair)-c if v in walk else c for v, c in enumerate(old)]
    assert new == x['partial_result'] and proper(partial, new)
    restored = x['restored']
    assert proper(target, restored) and [restored[v] for v in keep] == new
    # Rejection controls: the actual component cannot be used before weakening;
    # assigning the missing cap a neighbour's colour cannot reconstruct.
    whole_walk = {embed.index(keep[v]) for v in walk}
    assert not all(w in whole_walk for v in whole_walk for w in source[v]
                   if initial[w] in pair)
    invalid = restored.copy()
    invalid[x['removed']] = invalid[min(hole)]
    assert not proper(target, invalid)

    cycles = short_cycles(target)
    counts = Counter(map(len, cycles))
    cuts = Counter()
    for cycle in cycles:
        parts = components(target, set(target) - set(cycle))
        if len(parts) > 1:
            cuts[len(cycle)] += 1
            assert len(cycle) == 5 and len(parts) == 2 and len(parts[0]) == 1
    assert {str(k): v for k, v in counts.items()} == x['short_cycles']
    assert {str(k): v for k, v in cuts.items()} == x['separating_short_cycles']
    print('PASS: strict 33→34 strip reduction; whole-source obstruction; '
          'one partial switch; exact R004/R007 occurrences; short-cycle checks.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--configurations', type=Path, required=True)
    parser.add_argument('--check', type=Path, required=True)
    args = parser.parse_args()
    replay(args.configurations, args.check)


if __name__ == '__main__':
    main()
