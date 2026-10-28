#!/usr/bin/env python3
"""Replay the physical obstruction to retaining the fan's new quotient edge.

This checks one complete contraction field, exact vertex quotients and
rotations. It does not enumerate colouring cases or refute fan reducibility.
The accompanying Lean proof derives nonplanarity from the spherical edge
bound, independently of the subdivision witness checked here.
"""
import argparse
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import re

from audit_bounded_fan_transport import embedded_graph, lean_vector, proper
from bounded_fan_geometry import geometry, grow

if not __debug__:
    raise SystemExit('Run without Python optimization: assertions are audit checks.')


def adjacency(stars):
    graph = {u: set(row) for u, row in enumerate(stars)}
    for u, row in enumerate(stars):
        assert len(row) == len(graph[u]) and u not in row
        assert all(u in graph[v] for v in row)
    return graph


def edges(graph):
    return {tuple(sorted((u, v))) for u in graph for v in graph[u]}


def quotient(graph, image):
    assert set(image) == set(range(max(image) + 1))
    result = {u: set() for u in set(image)}
    for u, v in edges(graph):
        a, b = image[u], image[v]
        if a != b:
            result[a].add(b)
            result[b].add(a)
    return result


def csr(source, name):
    pattern = r'def ' + name + r'Star\b.*?:=\s*row\s+(\d+)\s+("[^"]*")\s+\((.*?)\)'
    match = re.search(pattern, source, re.S)
    assert match is not None, name
    n, degree_code = int(match[1]), json.loads(match[2])
    neighbour_code = ''.join(json.loads(s) for s in re.findall(r'"[^"]*"', match[3]))
    assert len(degree_code) == n
    degrees = [ord(c) - 65 for c in degree_code]
    values = [ord(c) - 65 for c in neighbour_code]
    assert sum(degrees) == len(values) and all(0 <= v < n for v in values)
    result, start = [], 0
    for degree in degrees:
        result.append(values[start:start + degree])
        start += degree
    return result


def lookup(source, name):
    pattern = r'def ' + name + r'\b[^\n]*:= ConfigurationTable.lookup ("[^"]*")'
    match = re.search(pattern, source)
    assert match is not None, name
    return [ord(c) - 65 for c in json.loads(match[1])]


def audit(fixture, source, control):
    names = {'target': 'target_stars', 'auxiliary': 'source_stars',
             'native': 'native_quotient_stars', 'released': 'released_joint_stars',
             'direct': 'direct_joint_stars'}
    graphs = {}
    for name, key in names.items():
        assert csr(source, name) == fixture[key]
        graphs[name] = adjacency(fixture[key])
    for name in ('target', 'auxiliary', 'native', 'released'):
        graph, _ = embedded_graph(fixture[names[name]])
        assert graph == graphs[name]
    target, auxiliary = graphs['target'], graphs['auxiliary']
    assert len(target) == 27 and len(edges(target)) == 75
    assert min(map(len, target.values())) == 5
    old, new, marked = (tuple(sorted(fixture[k])) for k in
                        ('equal_old_edge', 'new_edge', 'marked_edge'))
    assert edges(auxiliary) - edges(target) == {old}
    assert edges(target) - edges(auxiliary) == {new}

    parent = geometry(7, 1)
    expected_source, grown, operation = grow(parent)
    for expected, actual in ((expected_source, auxiliary), (grown, target)):
        admitted = set(expected['adjacency'])
        for v, row in expected['adjacency'].items():
            assert actual[v] & admitted == row
    assert operation['old_edge'] == list(old)
    assert operation['new_edge'] == list(new)
    assert fixture['fan_ring'] == grown['ring']
    grown_core = [parent['hub'], operation['old_hat']] + parent['petals']
    assert fixture['fan_core'] == grown_core
    for v in grown_core:
        assert target[v] == grown['adjacency'][v]
    assert fixture['hub_vertex'] == 9 and fixture['hub_degree'] == 8
    assert [len(target[v]) for v in grown_core] == [8, 5, 5, 5, 6, 5]

    field = fixture['assignment']
    assert field == lean_vector(source, 'values') and len(field) == 27
    assert all(0 <= c < 4 for c in field)
    for graph, contracted in ((target, {marked}), (auxiliary, {marked, old})):
        assert {e for e in edges(graph) if field[e[0]] == field[e[1]]} == contracted
    assert field[new[0]] != field[new[1]]
    assert not proper(target, field)

    for name, key in (('nativeImage', 'native_image'), ('jointImage', 'joint_image'),
                      ('furtherImage', 'further_image'),
                      ('nativeRepresentative', 'native_representatives'),
                      ('jointRepresentative', 'joint_representatives')):
        assert lookup(source, name) == fixture[key]
    native_image, joint_image = fixture['native_image'], fixture['joint_image']
    assert quotient(target, native_image) == graphs['native']
    assert quotient(target, joint_image) == graphs['direct']
    assert quotient(auxiliary, joint_image) == graphs['released']
    assert all(fixture['further_image'][native_image[v]] == joint_image[v]
               for v in target)
    for name, key, image in (('nativeValues', 'native_values', native_image),
                             ('jointValues', 'joint_values', joint_image)):
        values = fixture[key]
        assert values == lean_vector(source, name)
        assert [values[image[v]] for v in target] == field
    assert proper(graphs['native'], fixture['native_values'])
    assert proper(graphs['direct'], fixture['joint_values'])
    assert proper(graphs['released'], fixture['joint_values'])
    added = tuple(sorted((joint_image[new[0]], joint_image[new[1]])))
    assert edges(graphs['direct']) - edges(graphs['released']) == {added}
    assert not edges(graphs['released']) - edges(graphs['direct'])

    # Independent, elementary verification of the saved K3,3 subdivision.
    left, right = (15, 16, 22), (17, 23, 24)
    branches, internal, pairs = set(left + right), set(), set()
    for path in fixture['internally_disjoint_paths']:
        assert len(path) == len(set(path))
        assert all(v in graphs['direct'][u] for u, v in zip(path, path[1:]))
        ends = tuple(path[::len(path) - 1])
        if ends[0] in right:
            ends = ends[::-1]
        assert ends in set(product(left, right)) and ends not in pairs
        pairs.add(ends)
        middle = set(path[1:-1])
        assert not middle & (branches | internal)
        internal |= middle
    assert pairs == set(product(left, right))

    control_image = lookup(source, 'controlImage')
    assert control_image == [0, 1, 1] + list(range(2, 24))
    control_quotient = adjacency(csr(source, 'control'))
    assert control_quotient == quotient(adjacency(control['target_stars']), control_image)
    counts = {name: dict(vertices=len(g), edges=len(edges(g)), darts=2 * len(edges(g)))
              for name, g in graphs.items()}
    counts['control'] = dict(vertices=24, edges=len(edges(control_quotient)), darts=134)
    assert counts['native'] == dict(vertices=26, edges=72, darts=144)
    assert counts['released'] == dict(vertices=25, edges=69, darts=138)
    assert counts['direct'] == dict(vertices=25, edges=70, darts=140)
    assert len(edges(control_quotient)) == 67
    assert counts['direct']['edges'] > 3 * counts['direct']['vertices'] - 6
    assert counts['control']['edges'] > 3 * counts['control']['vertices'] - 6
    return dict(status='EXACT_QUOTIENT_SOURCE_OBSTRUCTION', counts=counts,
                same_complete_field=True, contracted_source_not_target_proper=True,
                released_rotation_spherical=True, k33_paths_checked=9,
                fan_reducibility_refuted=False, additional_certificates_removed=0)


def main():
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fixture', type=Path, default=here / 'fan-equality-source-fixture.json')
    parser.add_argument('--lean-source', type=Path,
                        default=here.parents[2] / 'lean/fourcolor-classical/MettapediaFourColor/FanEqualitySourceGeometry.lean')
    parser.add_argument('--control', type=Path, default=here / 'bounded-fan-transport-fixture.json')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    result = audit(json.loads(args.fixture.read_text()), args.lean_source.read_text(),
                   json.loads(args.control.read_text()))
    result['source_sha256'] = sha256(args.lean_source.read_bytes()).hexdigest()
    result['fixture_sha256'] = sha256(args.fixture.read_bytes()).hexdigest()
    text = json.dumps(result, indent=2) + '\n'
    if args.output:
        args.output.write_text(text)
    print(text, end='')


if __name__ == '__main__':
    main()
