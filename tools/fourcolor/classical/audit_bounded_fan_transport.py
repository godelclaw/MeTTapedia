#!/usr/bin/env python3
"""Replay the small physical obstruction to whole-parent fan transport.

The fixture contains one pair of embedded graphs and two component switches.
It is neither a fan reducibility certificate nor a colouring-case table.
The cut check below is a program check; the accompanying Lean module proves
planarity, minimum degree, whole-history obstruction and partial repair.
"""
import argparse
import ast
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import re

from bounded_fan_geometry import geometry, grow

if not __debug__:
    raise SystemExit('Run without Python optimization: assertions are audit checks.')


def connected_components(adjacency, active):
    remaining = set(active)
    result = []
    while remaining:
        v = min(remaining)
        remaining.remove(v)
        todo, component = [v], {v}
        while todo:
            for w in adjacency[todo.pop()] & remaining:
                remaining.remove(w)
                component.add(w)
                todo.append(w)
        result.append(component)
    return result


def embedded_graph(stars):
    adjacency = {v: set(row) for v, row in enumerate(stars)}
    for v, row in enumerate(stars):
        assert len(row) == len(set(row)) and v not in row
        assert all(v in adjacency[w] for w in row)
    assert len(connected_components(adjacency, adjacency)) == 1
    unseen = {(u, v) for u, row in enumerate(stars) for v in row}
    faces = []
    while unseen:
        start = min(unseen)
        dart, face = start, []
        while True:
            assert dart in unseen
            unseen.remove(dart)
            u, v = dart
            face.append(u)
            dart = v, stars[v][(stars[v].index(u) + 1) % len(stars[v])]
            if dart == start:
                break
        assert len(face) == 3
        faces.append(face)
    edges = sum(map(len, stars)) // 2
    assert len(stars) - edges + len(faces) == 2
    return adjacency, faces


def proper(adjacency, field):
    return all(field[v] != field[w] for v in adjacency for w in adjacency[v])


def small_cuts(adjacency):
    """Exact subset check: no <=4 cut; every 5-cut isolates one vertex."""
    n = len(adjacency)
    neighbours = [sum(1 << w for w in adjacency[v]) for v in range(n)]
    full = (1 << n) - 1
    checked, five = Counter(), []
    for k in range(1, 6):
        for cut in combinations(range(n), k):
            remaining = full ^ sum(1 << v for v in cut)
            sizes = []
            while remaining:
                reached, frontier = 0, remaining & -remaining
                while frontier:
                    reached |= frontier
                    todo, nearby = frontier, 0
                    while todo:
                        bit = todo & -todo
                        todo -= bit
                        nearby |= neighbours[bit.bit_length() - 1]
                    frontier = nearby & remaining & ~reached
                sizes.append(reached.bit_count())
                remaining &= ~reached
            checked[k] += 1
            if len(sizes) > 1:
                assert k == 5 and len(sizes) == 2 and min(sizes) == 1, (cut, sizes)
                five.append(dict(cut=cut, component_sizes=sizes))
    return dict(status='PROGRAM_CHECK_ONLY', subsets=checked, trivial_five_cuts=five)


def lean_vector(source, name):
    declaration = re.search(r'^def ' + re.escape(name) + r'\b[^\n]*:=\s*!\[', source, re.M)
    assert declaration is not None, name
    start, depth = declaration.end() - 1, 0
    for end in range(start, len(source)):
        depth += (source[end] == '[') - (source[end] == ']')
        if depth == 0:
            break
    else:
        raise AssertionError(('Unclosed literal', name))
    value = re.sub(r'\bc([0-3])\b', r'\1', source[start:end + 1])
    return ast.literal_eval(value)


def audit(fixture, lean_source):
    assert fixture['source_stars'] == lean_vector(lean_source, 'sourceStars')
    assert fixture['target_stars'] == lean_vector(lean_source, 'targetStars')
    assert fixture['source_colour'] == lean_vector(lean_source, 'assignment')
    assert fixture['target_colour'] == lean_vector(lean_source, 'restoredValues')
    assert fixture['components'] == lean_vector(lean_source, 'switchChain')
    state_source = lean_source.split('def values :', 1)[1].split('theorem partial_proper', 1)[0]
    literal_states = [ast.literal_eval(re.sub(r'\bc([0-3])\b', r'\1', row))
                      for row in re.findall(r'=>\s*!(\[[^\n]+\])', state_source)]
    assert fixture['partial_fields'] == literal_states
    assert [a for a, _ in fixture['colour_pairs']] == lean_vector(lean_source, 'firstColour')
    assert [b for _, b in fixture['colour_pairs']] == lean_vector(lean_source, 'secondColour')
    source, source_faces = embedded_graph(fixture['source_stars'])
    target, target_faces = embedded_graph(fixture['target_stars'])
    n = len(source)
    assert n == len(target) == 25
    assert min(map(len, source.values())) >= 5
    assert min(map(len, target.values())) >= 5
    old, new = map(frozenset, (fixture['old_edge'], fixture['new_edge']))
    source_edges = {frozenset((v, w)) for v in source for w in source[v]}
    target_edges = {frozenset((v, w)) for v in target for w in target[v]}
    assert source_edges - target_edges == {old}
    assert target_edges - source_edges == {new}

    # Full native stars, not only a graph-shape match.
    parent = geometry(7, 0)
    comparison, grown, _ = grow(parent)
    for v, row in parent['adjacency'].items():
        assert source[v] & set(parent['adjacency']) == row
    for graph, actual in ((comparison, source), (grown, target)):
        for v, row in graph['adjacency'].items():
            assert actual[v] & set(graph['adjacency']) == row
    for v in parent['core']:
        assert source[v] == parent['adjacency'][v]
    for v in fixture['target_core']:
        assert target[v] == grown['adjacency'][v]
    assert [len(source[v]) for v in fixture['parent_core']] == [7, 5, 5, 5, 5]
    assert [len(target[v]) for v in fixture['target_core']] == [8, 5, 5, 5, 5, 5]

    colour = fixture['source_colour']
    assert proper(source, colour) and colour[8] == colour[13]
    bichromatic = []
    for a, b in combinations(range(4), 2):
        components = connected_components(source, (v for v in source if colour[v] in (a, b)))
        assert len(components) == 1
        bichromatic.append(dict(colours=[a, b], connected_vertices=sorted(components[0])))

    deleted = fixture['deleted_vertex']
    keep = [v for v in range(n) if v != deleted]
    hole = {i: {keep.index(w) for w in source[v] if w != deleted}
            for i, v in enumerate(keep)}
    fields = fixture['partial_fields']
    assert fields[0] == [colour[v] for v in keep]
    assert all(proper(hole, field) for field in fields)
    for i, (a, b) in enumerate(fixture['colour_pairs']):
        walk = fixture['components'][i]
        component = set(walk)
        assert all(v in hole[u] for u, v in zip(walk, walk[1:]))
        actual = connected_components(hole, (v for v in hole if fields[i][v] in (a, b)))
        assert component in actual
        updated = [a + b - c if v in component else c for v, c in enumerate(fields[i])]
        assert updated == fields[i + 1]
    assert proper(target, fixture['target_colour'])
    assert fields[-1] == [fixture['target_colour'][v] for v in keep]
    return dict(status='PHYSICAL_OBSTRUCTION_AND_SELECTED_PARTIAL_REPAIR',
                fan_reducibility_refuted=False, certificates_removed=0,
                vertices=n, source_faces=len(source_faces), target_faces=len(target_faces),
                minimum_degree=5, bichromatic_supports=bichromatic,
                partial_switches=len(fields) - 1,
                source_cuts=small_cuts(source), target_cuts=small_cuts(target))


def main():
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fixture', type=Path, default=here / 'bounded-fan-transport-fixture.json')
    parser.add_argument('--lean-source', type=Path,
                        default=here.parents[2] / 'lean/fourcolor-classical/MettapediaFourColor/BoundedFanHistoryObstruction.lean')
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    data, source = args.fixture.read_bytes(), args.lean_source.read_bytes()
    result = audit(json.loads(data), source.decode())
    result.update(fixture_sha256=sha256(data).hexdigest(), source_sha256=sha256(source).hexdigest())
    args.output.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({k: result[k] for k in ('status', 'vertices', 'partial_switches', 'certificates_removed')}))


if __name__ == '__main__':
    main()
