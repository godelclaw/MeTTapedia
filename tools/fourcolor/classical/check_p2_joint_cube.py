#!/usr/bin/env python3
"""Replay a six-port joint Kempe-cube countermodel.

The signed noncrossing count coefficients are reused from
p2_small_fillings_probe.py, following Dvorak and Lidicky, Coloring count
cones of planar graphs, arXiv:1907.04066v2, Section 2. Equal word fibres
glue all three pair-cube decompositions onto one finite state set.

An independent verifier checks the resulting transitions and enumerates
the literal path and rim graphs. This is an abstract obstruction to the
listed boundary laws, not a planar exterior, a physical trapped class,
a P2 refutation, a Lean theorem, or a catalogue reduction.
"""
from __future__ import annotations

import argparse
import ast
from collections import Counter
import hashlib
import itertools as it
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
HELPER = HERE / 'p2_small_fillings_probe.py'
RECEIPT = HERE / 'p2-joint-cube-measurements.json'
PAIRS = tuple(tuple(c for c in range(3) if c != omit) for omit in range(3))
WORDS = tuple(it.product(range(3), repeat=6))


def signatures():
    """Read only the committed literal, without executing unrelated probes."""
    tree = ast.parse(HELPER.read_text())
    values = [ast.literal_eval(node.value) for node in tree.body
              if isinstance(node, ast.Assign) and any(
                  isinstance(t, ast.Name) and t.id == 'SIGNATURES'
                  for t in node.targets)]
    assert len(values) == 1
    terms = [(sorted(tuple(p) for p in signature), weight)
             for signature, weight in values[0]]
    assert len(terms) == 28 and all(weight > 0 for _, weight in terms)
    for signature, _ in terms:
        endpoints = [p for a, b, _ in signature for p in (a, b)]
        assert len(set(endpoints)) == len(endpoints)
        assert all(0 <= a < b < 6 for a, b, _ in signature)
        assert not any(a < c < b < d or c < a < d < b
                       for (a, b, _), (c, d, _) in it.combinations(signature, 2))
    return terms


def compatible(signature, omit, word):
    return ({p for p, c in enumerate(word) if c != omit} ==
            {p for a, b, _ in signature for p in (a, b)} and
            all((word[a] != word[b]) == unequal for a, b, unequal in signature))


def build():
    """Construct common atoms and pull each pair's cube actions onto them."""
    terms = signatures()
    blocks = [{w: [(t, copy) for t, (s, weight) in enumerate(terms)
                    if compatible(s, omit, w) for copy in range(weight)]
               for w in WORDS} for omit in range(3)]
    counts = [{w: len(v) for w, v in byword.items()} for byword in blocks]
    assert counts[0] == counts[1] == counts[2]
    atoms = tuple((w, i) for w in WORDS for i in range(counts[0][w]))
    index = {atom: i for i, atom in enumerate(atoms)}
    current = [{atom: byword[atom[0]][atom[1]] for atom in atoms}
               for byword in blocks]
    lookup = [{(block, atom[0]): atom for atom, block in cubes.items()}
              for cubes in current]
    assert all(len(mapping) == len(atoms) for mapping in lookup)
    rows = []
    for atom in atoms:
        w, fibre = atom
        mates, elementary = [], []
        for omit in range(3):
            block = current[omit][atom]
            s = terms[block[0]][0]
            mate, moves = list(range(6)), []
            a, b = PAIRS[omit]
            for p, q, _ in s:
                mate[p], mate[q] = q, p
                target = list(w)
                for endpoint in (p, q):
                    target[endpoint] = b if w[endpoint] == a else a
                moves.append(index[lookup[omit][block, tuple(target)]])
            mates.append(mate)
            elementary.append(moves)
        rows.append({'id': index[atom], 'word': list(w), 'fibre': fibre,
                     'mates': mates, 'elementary': elementary})
    cube_counts = [len(set(c.values())) for c in current]
    dimensions = [dict(sorted(Counter(len(terms[t][0]) for t, _ in set(c.values())).items()))
                  for c in current]
    return rows, cube_counts, dimensions


def patch_words(nv, edges, owners):
    """Independent literal Tait-star backtracking; no symbolic rim seeds."""
    ports = [[] for _ in range(nv)]
    for p, v in enumerate(owners):
        ports[v].append(p)
    used, answer = [set() for _ in range(nv)], set()

    def visit(e):
        if e == len(edges):
            vertices = [v for v in range(nv) if ports[v]]
            choices = [list(it.permutations(set(range(3)) - used[v])) for v in vertices]
            for combo in it.product(*choices):
                word = [None] * len(owners)
                for v, colours in zip(vertices, combo):
                    assert len(colours) == len(ports[v])
                    for p, c in zip(ports[v], colours):
                        word[p] = c
                answer.add(tuple(word))
            return
        a, b = edges[e]
        for colour in set(range(3)) - used[a] - used[b]:
            used[a].add(colour)
            used[b].add(colour)
            visit(e + 1)
            used[a].remove(colour)
            used[b].remove(colour)

    visit(0)
    return answer


def verify(rows):
    """Verify explicit rows without referring to signed terms or cube fibres."""
    path = patch_words(4, [(0, 1), (1, 2), (2, 3)], [0, 2, 3, 3, 1, 0])
    rim = patch_words(8, [(i, (i + 1) % 8) for i in range(8)] + [(1, 5)],
                      [0, 2, 3, 4, 6, 7])
    extra = {w for a, b in it.permutations(range(3), 2)
             for w in [(a, b, a, b, a, a), (a, b, b, b, a, b)]}
    ready = rim | extra
    words = {tuple(r['word']) for r in rows}
    parity = {w for w in WORDS if all(w.count(c) % 2 == 0 for c in range(3))}
    assert len(path) == 48 and len(rim) == 75 and len(path & rim) == 6
    assert len(ready) == 87 and words == parity - ready
    assert words & path == path - rim and not words & ready
    assert all(r['id'] == i for i, r in enumerate(rows))
    joint = {}
    subset_moves = 0
    for row in rows:
        w = tuple(row['word'])
        mates = tuple(tuple(m) for m in row['mates'])
        assert (w, mates) not in joint
        joint[w, mates] = row['id']
        for omit, mate in enumerate(mates):
            assert all(mate[mate[p]] == p for p in range(6))
            assert all((mate[p] != p) == (w[p] != omit) for p in range(6))
            chords = [(p, q) for p, q in enumerate(mate) if p < q]
            assert len(chords) == len(row['elementary'][omit])
            assert not any(a < c < b < d or c < a < d < b
                           for (a, b), (c, d) in it.combinations(chords, 2))
            a, b = PAIRS[omit]
            for j, (p, q) in enumerate(chords):
                nxt = rows[row['elementary'][omit][j]]
                expected = list(w)
                for endpoint in (p, q):
                    expected[endpoint] = b if w[endpoint] == a else a
                assert expected == nxt['word'] and list(mate) == nxt['mates'][omit]
                assert nxt['elementary'][omit][j] == row['id']
                for k in range(len(chords)):
                    left = nxt['elementary'][omit][k]
                    right = rows[row['elementary'][omit][k]]['elementary'][omit][j]
                    assert left == right
            targets = set()
            for mask in range(1 << len(chords)):
                target, expected = row['id'], list(w)
                for j, (p, q) in enumerate(chords):
                    if mask >> j & 1:
                        target = rows[target]['elementary'][omit][j]
                        for endpoint in (p, q):
                            expected[endpoint] = b if w[endpoint] == a else a
                assert rows[target]['word'] == expected
                targets.add(target)
            assert len(targets) == 1 << len(chords)
            subset_moves += len(targets)
    for perm in it.permutations(range(3)):
        for row in rows:
            w, mates = tuple(perm[c] for c in row['word']), [None] * 3
            for old in range(3):
                mates[perm[old]] = tuple(row['mates'][old])
            target = rows[joint[w, tuple(mates)]]
            for old in range(3):
                for j, dest in enumerate(row['elementary'][old]):
                    nxt, mapped = rows[dest], [None] * 3
                    for p in range(3):
                        mapped[perm[p]] = tuple(nxt['mates'][p])
                    assert target['elementary'][perm[old]][j] == joint[
                        tuple(perm[c] for c in nxt['word']), tuple(mapped)]
    seen, queue = {0}, [0]
    for state in queue:
        for dest in it.chain.from_iterable(rows[state]['elementary']):
            if dest not in seen:
                seen.add(dest)
                queue.append(dest)
    assert len(seen) == len(rows) == 108
    assert rows[0]['word'] == [0, 0, 0, 1, 0, 1]
    assert tuple(rows[0]['word']) in path
    return {'states': len(rows), 'joint_profiles': len(joint), 'positive_words': len(words),
            'kempe_components': 1, 'elementary_directed_moves': sum(
                sum(map(len, r['elementary'])) for r in rows),
            'component_subset_moves': subset_moves, 'literal_path_words': len(path),
            'literal_rim_words': len(rim), 'direct_path_rim_words': len(path & rim),
            'path_words_in_model': len(words & path),
            'path_states': sum(tuple(r['word']) in path for r in rows),
            'rim_states': 0, 'ready_states': 0}


def replay():
    rows, cube_counts, dimensions = build()
    checked = verify(rows)
    data = json.dumps(rows, sort_keys=True, separators=(',', ':')).encode()
    return {
        'schema': 1,
        'evidence': 'COMPLETE_FINITE_ABSTRACT_JOINT_CUBE_COUNTERMODEL',
        'scope': 'Necessary boundary laws with shared states and all three pair actions; no physical planar realization.',
        'source': 'https://arxiv.org/pdf/1907.04066v2',
        'attribution': 'Dvorak and Lidicky, Section 2: signed noncrossing count identities. Coefficients reused from p2_small_fillings_probe.py.',
        'model': {**checked, 'signed_terms': 28, 'pair_cube_counts': cube_counts,
                  'cube_dimensions': [{str(k): v for k, v in d.items()} for d in dimensions],
                  'noncrossing': True, 'exact_boundary_updates': True,
                  'commuting_involutions_within_pairs': True,
                  'all_six_colour_permutations_equivariant': True,
                  'path_witness': [1, 1, 1, 2, 1, 2]},
        'state_rows_sha256': hashlib.sha256(data).hexdigest(),
        'source_sha256': {p.name: hashlib.sha256(p.read_bytes()).hexdigest()
                          for p in [Path(__file__), HELPER]},
        'limitations': [
            'The atoms are shared abstract states, not reconstructed graph colourings.',
            'No physical trapped class, P2 refutation or unconditional compaction is established.',
            'Shared interior components, facial geometry and minimal-counterexample constraints are not encoded.',
            'This is a program replay, not a kernel certificate or a proof that geometry-sensitive composition is impossible.',
        ],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    result = replay()
    if args.check:
        assert result == json.loads(RECEIPT.read_text())
        print('P2 joint-cube replay passed: 108 shared states; no physical realization claimed.')
    else:
        print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
