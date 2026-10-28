#!/usr/bin/env python3
"""Independently replay facial-hole colour laws and both embedded consumers.

The Lean selection proof uses actual complementary components and spherical
separation. This program checks its small colour identities and reconstructs
both complete rotation systems. It is not a uniform strip-repair proof.
"""

import argparse
import ast
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import re

from audit_capped_triangle_strip import geometry

if not __debug__:
    raise SystemExit('Run without Python optimization: assertions are audit checks.')


def cyclic(word):
    return all(word[i] != word[(i + 1) % len(word)] for i in range(len(word)))


def exits(word):
    return len(set(word)) < 4 or any(
        word.count(word[j]) == 1 for j in range(len(word) - 4))


def colour_law(n):
    words, responses = 0, 0
    for before in product(range(4), repeat=n):
        if not cyclic(before) or exits(before):
            continue
        words += 1
        assert len(set(before[n - 4:])) == 4
        for side in (0, 1):
            u, v = n - 4 + side, n - 2 + side
            a, b = before[u], before[v]
            for mask in range(1 << n):
                if not (mask >> u & 1) or mask >> v & 1:
                    continue
                after = tuple(b if c == a and mask >> i & 1 else
                              a if c == b and mask >> i & 1 else c
                              for i, c in enumerate(before))
                if cyclic(after):
                    assert exits(after), (before, mask, after)
                    responses += 1
    return dict(degree=n, admitted_bad_colour_words=words,
                proper_partial_transposition_responses=responses,
                target_count=n - 4)


def sphere(turns):
    disk = geometry(turns)
    ring = disk['ring']
    apex = len(disk['adjacency'])
    faces = disk['faces'][:-1] + [
        [ring[(i + 1) % len(ring)], ring[i], apex] for i in range(len(ring))]
    adjacency = {v: set() for v in range(apex + 1)}
    successor = {}
    for face in faces:
        assert len(face) == len(set(face)) == 3
        for previous, v, following in zip(face[-1:] + face[:-1], face, face[1:] + face[:1]):
            adjacency[v].update((previous, following))
            assert (v, following) not in successor
            successor[v, following] = previous
    assert set(successor) == {(u, v) for u, ns in adjacency.items() for v in ns}
    rows = []
    for v, neighbours in adjacency.items():
        w, row = min(neighbours), []
        while w not in row:
            row.append(w)
            w = successor[v, w]
        assert row[0] == w and set(row) == neighbours
        rows.append(row)
    n, darts = len(rows), len(successor)
    assert n - darts // 2 + len(faces) == 2 and darts == 6 * n - 12
    for v in disk['core']:
        assert adjacency[v] == disk['adjacency'][v]
    return rows, disk['core'], darts


def audit_geometry(source):
    result = []
    for name, turns in [('straight', 'L'), ('bent', 'LL')]:
        rows, core, darts = sphere(turns)
        match = re.search(r'def ' + name + r'Stars\b.*?:=\s*!(\[.*?\])\nprivate', source, re.S)
        assert match is not None, name
        assert rows == ast.literal_eval(match[1])
        for degree in (5, 6):
            stem = name + str(degree)
            head = re.search(r'def ' + stem + r'Port\b.*?v ≠ (\d+).*?⟨\(!\[([^]]+)\]', source, re.S)
            assert head is not None, stem
            hub = int(head[1])
            ports = [int(v) for v in head[2].split(',')]
            assert len(ports) == degree and set(ports) == set(rows[hub])
            offset = rows[hub].index(ports[0])
            assert ports == rows[hub][offset:] + rows[hub][:offset]
            assert set(ports[:degree - 4]) <= set(core)
            result.append(dict(consumer=stem, vertices=len(rows), darts=darts,
                               hole=hub, degree=degree, ordered_neighbours=ports,
                               core_targets=ports[:degree - 4]))
    return result


def main():
    root = Path(__file__).resolve().parents[3]
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    modules = ['FacialHoleMobility', 'FacialHoleExchange',
               'FacialHoleExamples', 'FacialHoleMobilityAudit']
    sources = {name: root / 'lean/fourcolor-classical/MettapediaFourColor' / (name + '.lean')
               for name in modules}
    laws = [colour_law(n) for n in (5, 6)]
    assert [r['admitted_bad_colour_words'] for r in laws] == [48, 168]
    assert [r['proper_partial_transposition_responses'] for r in laws] == [576, 4416]
    result = dict(status='EXACT_COLOUR_AND_EMBEDDED_GEOMETRY_REPLAY', colour_laws=laws,
                  consumers=audit_geometry(sources['FacialHoleExamples'].read_text()),
                  source_sha256={name: sha256(p.read_bytes()).hexdigest() for name, p in sources.items()},
                  original_certificates_removed=0,
                  uniform_strip_repair_claimed=False)
    text = json.dumps(result, indent=2) + '\n'
    if args.output:
        args.output.write_text(text)
    print(text, end='')


if __name__ == '__main__':
    main()
