#!/usr/bin/env python3
"""Replay two consumers of one conditional pentagon repair law.

Only independent rank certificates and actual components are checked. There
is no colouring search or class enumeration. The source catalogue, due to
Robertson, Sanders, Seymour and Thomas, is obtained separately; the pinned
decoder retains Gonthier/Werner and Chris Emery attribution.

This does not show that arbitrary strip occurrences supply the forest
hypotheses. It records two actual inputs of different lengths and exteriors.
"""

import argparse
from hashlib import sha256
import json
from pathlib import Path

from audit_capped_triangle_strip import ROOT, geometry, map_iso, proper
from audit_strip_strict_repair import occurrence_checked, rotations_checked
from configuration_map_isomorphism import EXPECTED_HASHES, records

if not __debug__:
    raise SystemExit('Run without Python optimization: assertions are audit checks.')

LEAN = Path('lean/fourcolor-classical/MettapediaFourColor')


def rank_checked(adjacency, colours, pair, rank):
    assert sorted(rank) == list(range(len(adjacency)))
    for v, neighbours in adjacency.items():
        if colours[v] not in pair:
            continue
        later = [w for w in neighbours if colours[w] in pair and rank[v] < rank[w]]
        assert len(later) <= 1


def replay(configurations, receipt):
    payload = json.loads(receipt.read_text())
    folder = receipt.parent
    source = configurations.read_bytes()
    assert sha256(source).hexdigest() == EXPECTED_HASHES['configurations']
    catalogue = records(source.decode())
    for name, digest in payload['lean_sources_sha256'].items():
        assert sha256((ROOT / LEAN / name).read_bytes()).hexdigest() == digest
    text = ''.join((ROOT / LEAN / 'PentagonWeakeningConsumers.lean').read_text().split())
    array = lambda values: '![' + ','.join(map(str, values)) + ']'
    rows = lambda values: '![' + ','.join('[' + ','.join(map(str, ns)) + ']'
                                        for ns in values) + ']'
    colour_literal = lambda values: '![' + ','.join('c' + str(c) for c in values) + ']'
    first_ref = payload['first']['reference']
    assert first_ref == 'strip-strict-repair.json'
    first_data = (folder / first_ref).read_bytes()
    assert sha256(first_data).hexdigest() == payload['first']['reference_sha256']
    first = json.loads(first_data)['fixture'] | payload['first']
    second = payload['second']
    for number, fixture in enumerate((first, second)):
        stars, target_stars = fixture['source_stars'], fixture['target_stars']
        colours = fixture['source_colours']
        source_graph = rotations_checked(stars)
        target = rotations_checked(target_stars)
        assert proper(source_graph, colours) and len(source_graph) + 1 == len(target)
        embed = fixture['include'] if number == 0 else fixture['embed']
        assert len(set(embed)) == len(source_graph)
        removed, = set(target) - set(embed)
        f, u, d, c, z = fixture['ports']
        assert target[removed] == {embed[v] for v in (f, u, d, c, z)}
        weakened = {v: {w for w in source_graph if embed[w] in target[embed[v]]}
                    for v in source_graph}
        for v in source_graph:
            assert weakened[v] <= source_graph[v]
        differences = {frozenset((v, w)) for v in source_graph
                       for w in source_graph[v] - weakened[v]}
        assert differences == {frozenset((f, d)), frozenset((f, u))}
        assert all(y in source_graph[x] for x, y in
                   ((f, u), (f, d), (u, d), (f, c), (d, c), (f, z), (u, z)))
        for label, other in [('FD', d), ('FU', u)]:
            pair = colours[f], colours[other]
            rank = fixture['ranks' + label]
            rank_checked(source_graph, colours, pair, rank)
            assert array(rank) in text
        if number == 1:
            assert rows(stars) in text and rows(target_stars) in text
            assert colour_literal(colours) in text and array(embed) in text
        for turns, ordinal, data_stars, key in fixture['occurrences']:
            canonical = geometry(turns)
            assert map_iso(canonical, catalogue[ordinal-1]) is not None
            occurrence_checked(canonical, stars if data_stars == 'source' else target_stars,
                               fixture[key])

        result = colours.copy()
        if len({colours[v] for v in (f, u, d, c, z)}) == 4:
            endpoint = d if colours[z] != colours[d] else u
            pair = colours[f], colours[endpoint]
            support, todo = {endpoint}, [endpoint]
            while todo:
                for w in weakened[todo.pop()]:
                    if w not in support and colours[w] in pair:
                        support.add(w)
                        todo.append(w)
            assert f not in support
            assert all(w in support for v in support for w in weakened[v]
                       if colours[w] in pair)
            result = [sum(pair)-col if v in support else col for v, col in enumerate(colours)]
            assert proper(weakened, result)
        missing = set(range(4)) - {result[v] for v in (f, u, d, c, z)}
        assert missing
        restored = dict(zip(embed, result)) | {removed: min(missing)}
        assert proper(target, [restored[v] for v in range(len(target))])

        # A forged elimination order and a monochromatic reconstructed edge
        # both fail, exercising the independent supply and finishing guards.
        fake = [0] * len(colours)
        try:
            rank_checked(source_graph, colours, (colours[f], colours[d]), fake)
        except AssertionError:
            pass
        else:
            raise AssertionError('A forged forest order was accepted.')
        restored[removed] = restored[embed[f]]
        assert not proper(target, [restored[v] for v in range(len(target))])
    print('PASS: one shared conditional law; two independent forest supplies; '
          'R004→R007 and R007→R013; joint reconstruction and strict descent.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--configurations', type=Path, required=True)
    parser.add_argument('--check', type=Path, required=True)
    args = parser.parse_args()
    replay(args.configurations, args.check)


if __name__ == '__main__':
    main()
