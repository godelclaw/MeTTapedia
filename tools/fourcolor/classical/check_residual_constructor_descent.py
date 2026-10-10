#!/usr/bin/env python3
"""Replay one complete strict descent and its common colouring witnesses.

Every original dart star and ordered port is checked before replacement.
The saved repair steps are replayed on their actual cut-open components,
including closed components. Supplied rim witnesses avoid colouring search.
The terminal has a
literal thirty-edge colouring; all eighteen reconstructed maps are checked.

This is one finite program-checked history, not universal repair, an
unbounded supply theorem or a Lean-certified occurrence bridge.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re

import networkx as nx

from check_branched_constructor_repair import (
    class_check, data, edge, outside_field, proper, rotation_hash,
)
from check_branched_corner_supply import identify
from fullerene_patch_replacements import template, replace, reexpand, same_rotation

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
RECEIPT = HERE / 'residual-constructor-descent-replay.json'


def field_hash(field):
    return hashlib.sha256(json.dumps(sorted(field.items())).encode()).hexdigest()


def literal_b03_fidelity():
    source = ROOT / 'lean/mettapedia/Mettapedia/GraphTheory/FourColor/FullereneB03Geometry.lean'
    text = source.read_text()
    patch = template('B', 0, 3)
    n, positions, chords = patch['layout']
    chord_pairs = sorted((a, b) for a, b in chords.items() if a < b)
    start = list(range(n))+[a for a, _ in chord_pairs]
    finish = list(range(1, n))+[0]+[b for _, b in chord_pairs]
    for name, expected in [('largeStart', start), ('largeFinish', finish),
                           ('largePort', positions),
                           ('smallPort', [v for v, _ in patch['ports']])]:
        match = re.search(r'def '+name+r'\b[^\n]*:= !\[([0-9,]+)\]', text)
        assert match and list(map(int, match[1].split(','))) == expected
    assert 'def smallStart (i : Fin 11) : Fin 12 := i.castSucc' in text
    assert 'def smallFinish (i : Fin 11) : Fin 12 := i.succ' in text
    for label, count in [('small', 11), ('large', 29)]:
        stars = text[text.index('def '+label+'Star '):text.index('def '+label+'Slot ')]
        actual = []
        for e, side, p in re.findall(r'\.inl \((\d+),(true|false)\)|\.inr (\d+)', stars):
            actual.append(2*int(e)+(side == 'true') if e else 2*count+int(p))
        expected = []
        if label == 'small':
            for v, star in enumerate(patch['old_stars']):
                for kind, w in reversed(star):
                    expected.append(2*min(v, w)+(w < v) if kind == 'v' else 22+w)
        else:
            for v in range(n):
                previous, following = 2*((v-1) % n)+1, 2*v
                if v in chords:
                    k = next(k for k, pair in enumerate(chord_pairs) if v in pair)
                    extra = 2*(n+k)+(v == chord_pairs[k][1])
                    expected += [previous, extra, following]
                else:
                    expected += [previous, following, 58+positions.index(v)]
        assert actual == expected, 'The complete program stars disagree with Lean.'
    return hashlib.sha256(text.encode()).hexdigest()


def reconstruct(smaller, source, reading, path, ports, layout, field, step):
    retained, edges, _, _ = data(smaller, path, ports)
    actual = tuple(field[e] for e in edges)+tuple(field[edge(v, w)] for v, w in ports)
    for switch in step['history']:
        pair = tuple(switch['pair'])
        assert len(set(pair)) == 2 and set(pair) <= {1, 2, 3}
        selected = set(switch['component_vertices'])
        active = nx.Graph()
        active.add_nodes_from(retained)
        active.add_edges_from(e for e, c in zip(edges, actual) if c in pair)
        assert selected in list(nx.connected_components(active))
        changed = list(actual)
        for k, e in enumerate(edges):
            if set(e) <= selected and changed[k] in pair:
                changed[k] = sum(pair)-changed[k]
        touched = []
        for k, (_, w) in enumerate(ports):
            if w in selected and changed[len(edges)+k] in pair:
                changed[len(edges)+k] = sum(pair)-changed[len(edges)+k]
                touched.append(k)
        assert touched == switch['ordered_ports_changed']
        actual = tuple(changed)
        exterior = outside_field(edges, ports, actual)
        assert all({exterior[edge(v, w)] for w in smaller[v]} == {1, 2, 3}
                   for v in retained)
    size, positions, chords = layout
    cycle = step['rim_cycle_colours']
    rungs = dict(step['rim_chord_colours'])
    assert len(cycle) == size and set(cycle) <= {1, 2, 3}
    assert len(rungs) == len(step['rim_chord_colours'])
    assert set(rungs) == {a for a, b in chords.items() if a < b}
    assert set(rungs.values()) <= {1, 2, 3}
    vertices = reading['vertices']
    result = dict(zip(edges, actual))
    for k, (_, w) in enumerate(ports):
        result[edge(vertices[positions[k]], w)] = actual[len(edges)+k]
    for k, v in enumerate(vertices):
        result[edge(v, vertices[(k+1) % size])] = cycle[k]
    for k, colour in rungs.items():
        result[edge(vertices[k], vertices[chords[k]])] = colour
    assert proper(source, result)
    return result


def replay(record):
    fidelity = literal_b03_fidelity()
    cases = json.loads((HERE / 'stopped-row-command-inputs.json').read_text())['cases']
    case = next(c for c in cases if c['id'] == record['source'])
    source = {v: list(map(int, row.split(',')))
              for v, row in enumerate(case['source_rotation'].split(';'))}
    original = source
    chain = []
    vertex_sequence = [len(source)]
    for step in record['steps']:
        assert rotation_hash(source) == step['source_hash']
        patch = template(*step['constructor'], mirror=step['mirror'])
        inside = set(step['inside'])
        reading = identify(source, inside, patch['piece'])
        assert reading is not None
        smaller, path = replace(source, inside, reading, patch)
        assert rotation_hash(smaller) == step['smaller_hash']
        assert len(smaller)+patch['old_size'] == len(source)
        ports = [(path[v], reading['ordered_ports'][p][1])
                 for p, (v, _) in enumerate(patch['ports'])]
        exterior = nx.Graph()
        exterior.add_nodes_from(set(source)-inside)
        exterior.add_edges_from((v, w) for v in exterior for w in source[v]
                                if w in exterior)
        assert nx.is_connected(exterior)
        for rotation in (source, smaller):
            assert set(map(len, class_check(rotation)[1])) <= {5, 6}
        rebuilt, rim = reexpand(smaller, path, ports, patch)
        rename = {v: v for v in source if v not in inside}
        rename.update(zip(rim, reading['vertices']))
        decoded = {rename[v]: [rename[w] for w in ns]
                   for v, ns in rebuilt.items()}
        assert same_rotation(source, decoded)
        chain.append((source, smaller, reading, path, ports, patch, step))
        source = smaller
        vertex_sequence.append(len(source))
    assert vertex_sequence == record['vertex_sequence']
    field = {tuple(e): c for e, c in record['terminal_colouring']}
    assert len(source) == 20 and len(field) == 30 and proper(source, field)
    assert rotation_hash(source) == record['terminal_rotation_hash']
    switches = Counter()
    for source, smaller, reading, path, ports, patch, step in reversed(chain):
        assert field_hash(field) == step['input_field_hash']
        field = reconstruct(smaller, source, reading, path, ports,
                            patch['layout'], field, step)
        assert field_hash(field) == step['output_field_hash']
        switches[len(step['history'])] += 1
    assert proper(original, field)
    result = dict(source=record['source'], vertex_sequence=vertex_sequence,
                  strict_replacements=len(chain), source_reconstructed=True,
                  common_intermediate_witnesses=True,
                  native_terminal_coloured=True,
                  switch_count_histogram={str(k): v for k, v in sorted(switches.items())},
                  all_exteriors_connected=True,
                  all_maps_bridgeless_spherical_cubic=True,
                  all_maps_have_only_pentagons_and_hexagons=True,
                  every_literal_inverse_replayed=True,
                  colouring_search_repeated=False,
                  lean_b03_source_sha256=fidelity,
                  universal_repair_proved=False, unbounded_supply_proved=False)
    assert result == record['summary']
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true', help='Replay the saved witnesses.')
    args = parser.parse_args()
    print(json.dumps(replay(json.loads(RECEIPT.read_text())), indent=2))
