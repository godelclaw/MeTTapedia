#!/usr/bin/env python3
"""Replay the small abstract counterexample to closure-only fan merging.

All old and fresh vertex values are retained jointly. The input relation
is not asserted to be the total colouring trace of any planar graph.
"""
import argparse
from hashlib import sha256
from itertools import permutations, product
import json
from pathlib import Path
import re

if not __debug__:
    raise SystemExit('Run without Python optimization: assertions are audit checks.')


def trace(values):
    return tuple(values[i] ^ values[(i + 1) % len(values)] for i in range(len(values)))


def before(word):
    if len(word) != 5 or 0 in word:
        return False
    value, vertices = 0, []
    for colour in word:
        vertices.append(value)
        value ^= colour
    return value == 0 and set(vertices) == set(range(4))


def triangle(word):
    return len(word) == 3 and set(word) == {1, 2, 3}


def matches(word, gram):
    stack = []
    if len(word) != len(gram):
        return False
    for colour, symbol in zip(word, gram):
        if symbol == 'B':
            if colour != 1:
                return False
        elif symbol == 'A':
            if colour not in (2, 3):
                return False
            stack.append(colour)
        else:
            if not stack or colour not in (2, 3):
                return False
            first = stack.pop()
            if (colour == first) != (symbol == 'C'):
                return False
    return not stack


def code_string(source, name):
    pattern = r'private def ' + name + r'\b.*?decodeGram\s+(.*?)\s+\('
    match = re.search(pattern, source, re.S)
    assert match is not None, name
    return ''.join(json.loads(s) for s in re.findall(r'"[^"]*"', match[1]))


def audit(source):
    palettes = tuple(permutations((1, 2, 3)))
    code = code_string(source, 'gram')
    three = code_string(source, 'triangleGram')
    assert len(code) == 150 and len(three) == 18
    words = {w for w in product(range(4), repeat=5) if before(w)}
    assert len(words) == 30
    generated, answers = set(), 0
    for rotation in range(5):
        for index, palette in enumerate(palettes):
            word = tuple(palette[i - 1] for i in (1, 1, 2, 1, 3))
            word = word[rotation:] + word[:rotation]
            gram = code[5 * (6 * rotation + index):5 * (6 * rotation + index + 1)]
            assert before(word) and matches(word, gram)
            generated.add(word)
            for result in product(range(4), repeat=5):
                if matches(result, gram):
                    assert before(result)
                    answers += 1
    assert generated == words
    for word in words:
        for palette in palettes:
            assert before(tuple(palette[c - 1] for c in word))
    for index, word in enumerate(palettes):
        gram = three[3 * index:3 * index + 3]
        assert matches(word, gram)
        for result in product(range(4), repeat=3):
            if matches(result, gram):
                assert triangle(result)

    # The same five old values serve both insertions and the merged one.
    upper, lower, old_fields = set(), set(), 0
    for u, a, b, c, z in product(range(4), repeat=5):
        if not before(trace((u, a, b, c, z))):
            continue
        old_fields += 1
        assert set((u, a, b, c, z)) == set(range(4))
        for x in set(range(4)) - {u, a, b}:
            for y in set(range(4)) - {x, b, c, z}:
                upper.add((u, x, y, z))
        for h in set(range(4)) - {u, a, b, c, z}:
            lower.add((u, h, z))
    proper_four = {v for v in product(range(4), repeat=4) if 0 not in trace(v)}
    assert upper == proper_four and len(upper) == 84 and not lower
    assert len({trace(v) for v in upper}) == 21
    return dict(status='EXACT_ABSTRACT_RELATION_COUNTEREXAMPLE',
                source_words=len(words), source_palette_orbits=5,
                source_vertex_fields=old_fields, checked_chromogram_answers=answers,
                upper_vertex_boundaries=len(upper), upper_edge_words=21,
                lower_vertex_boundaries=len(lower), planar_source_realization_claimed=False,
                fan_or_strip_reducibility_refuted=False, certificates_removed=0)


def main():
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean-source', type=Path,
                        default=here.parents[2] / 'lean/fourcolor-classical/MettapediaFourColor/FiveFanSemanticObstruction.lean')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    result = audit(args.lean_source.read_text())
    result['source_sha256'] = sha256(args.lean_source.read_bytes()).hexdigest()
    text = json.dumps(result, indent=2) + '\n'
    if args.output:
        args.output.write_text(text)
    print(text, end='')


if __name__ == '__main__':
    main()
