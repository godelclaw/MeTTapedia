"""Replay one boundary-fixed mixing obstruction, without search or solvers.

All geometry and both fields are literal data. Integer segment tests,
rotations, complete stars, ordered ports and current maximal bichromatic
components are checked independently of the Lean proof. No histories are
enumerated: transparency proves that every boundary-fixed history is
stationary. This is not an unrestricted L0 counterexample.
"""
from pathlib import Path
from functools import cmp_to_key
import argparse
import hashlib
import json
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
INPUT = HERE / 'hexagonal-patch-boundary-input.json'
RECEIPT = HERE / 'hexagonal-patch-boundary-replay.json'
LEAN = ROOT / 'lean/mettapedia/Mettapedia/GraphTheory/FourColor'


def orient(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])


def on_segment(a, b, c):
    return orient(a, b, c) == 0 and all(
        min(a[i], b[i]) <= c[i] <= max(a[i], b[i]) for i in (0, 1))


def intersects(a, b, c, d):
    return (orient(a, b, c)*orient(a, b, d) < 0
            and orient(c, d, a)*orient(c, d, b) < 0) or any((
                on_segment(a, b, c), on_segment(a, b, d),
                on_segment(c, d, a), on_segment(c, d, b)))


def angle_order(a, b):
    def half(v):
        return 0 if v[1] > 0 or (v[1] == 0 and v[0] >= 0) else 1
    if half(a) != half(b):
        return half(a)-half(b)
    cross = a[0]*b[1]-a[1]*b[0]
    return -1 if cross > 0 else 1 if cross < 0 else 0


def vector(source, name):
    literal = re.search(r'\bdef ' + name + r'\b[^\n]*:=\s*!\[([^\]]*)\]', source)
    assert literal, name
    return list(map(int, re.findall(r'\d+', literal[1])))


def replay():
    data = json.loads(INPUT.read_text())
    vertices = data['vertices']
    edges = data['internal_edges']
    owners = data['port_vertices']
    assert len(vertices) == 24 and len({tuple(v) for v in vertices}) == 24
    assert len(edges) == 30 and len({tuple(e) for e in edges}) == 30
    assert all(0 <= u < v < 24 for u, v in edges)
    assert len(owners) == len(set(owners)) == 12
    for a, b in edges:
        assert all(v in (a, b) or not on_segment(vertices[a], vertices[b], vertices[v])
                   for v in range(24))
    for i, (a, b) in enumerate(edges):
        for c, d in edges[:i]:
            if not {a, b} & {c, d}:
                assert not intersects(vertices[a], vertices[b], vertices[c], vertices[d])

    adjacent = [[] for _ in vertices]
    for a, b in edges:
        adjacent[a].append(b)
        adjacent[b].append(a)
    rotation = []
    for v, ns in enumerate(adjacent):
        rotation.append(sorted(ns, key=cmp_to_key(lambda a, b: angle_order(
            [vertices[a][i]-vertices[v][i] for i in (0, 1)],
            [vertices[b][i]-vertices[v][i] for i in (0, 1)]))))
    darts = [e for a, b in edges for e in ((a, b), (b, a))]
    lookup = {e: i for i, e in enumerate(darts)}
    alpha = [i ^ 1 for i in range(60)]
    rho = [lookup[a, rotation[a][(rotation[a].index(b)+1) % len(rotation[a])]]
           for a, b in darts]
    assert rho == data['rho'] and sorted(rho) == list(range(60))
    phi = [rho[alpha[d]] for d in range(60)]
    todo = set(range(60))
    computed_faces = []
    while todo:
        root = min(todo)
        face = [root]
        while phi[face[-1]] != root:
            assert phi[face[-1]] not in face
            face.append(phi[face[-1]])
        todo -= set(face)
        assert len({darts[d][0] for d in face}) == len(face)
        computed_faces.append(face)
    faces = sorted([f for f in computed_faces if len(f) == 6], key=min)
    outer, = [f for f in computed_faces if len(f) == 18]
    faces.append(outer)
    assert faces == data['face_darts'] and len(faces) == 8
    assert 24-30+len(faces) == 2
    outer_vertices = [darts[d][0] for d in outer]
    slots = data['outer_port_slots']
    assert len(slots) == len(set(slots)) == 12 and sorted(slots) == slots
    assert owners == [outer_vertices[i] for i in slots]
    assert set(owners) == {v for v, ns in enumerate(adjacent) if len(ns) == 2}
    assert all(len(ns) in (2, 3) for ns in adjacent)
    assert all(len(adjacent[v]) == 3 for v in range(24) if v not in outer_vertices)
    parent, depth = data['parent'], data['depth']
    assert len(parent) == len(depth) == 24 and depth[0] == 0
    assert all(parent[v] in adjacent[v] and depth[parent[v]] < depth[v]
               for v in range(1, 24))
    tags = data['bipartition']
    assert len(tags) == 24 and all(t in (0, 1) for t in tags)
    assert all(tags[a] != tags[b] for a, b in edges)

    incidence = list(map(set, edges))+[{v} for v in owners]
    stars = [[e for e, vs in enumerate(incidence) if v in vs] for v in range(24)]
    initial, other = data['initial'], data['other']
    for field in (initial, other):
        assert len(field) == 42 and all(c in (0, 1, 2) for c in field)
        assert all(len(es) == 3 and {field[e] for e in es} == {0, 1, 2} for es in stars)
    assert initial[30:] == other[30:] and initial != other
    actual_components = []
    for a, b in ((0, 1), (0, 2), (1, 2)):
        active = {e for e, c in enumerate(initial) if c in (a, b)}
        while active:
            root = min(active)
            component, queue = {root}, [root]
            for e in queue:
                for f in sorted(active-component):
                    if incidence[e] & incidence[f]:
                        component.add(f)
                        queue.append(f)
            active -= component
            assert any(e >= 30 for e in component)
            actual_components.append((a, b, component))
    chains = data['anchored_chains']
    assert len(chains) == len(actual_components) == 12
    for a, b, chain in chains:
        assert all(initial[e] in (a, b) for e in chain)
        assert all(e != f and incidence[e] & incidence[f] for e, f in zip(chain, chain[1:]))
        assert any(e >= 30 for e in chain)
        assert (a, b, set(chain)) in actual_components
    assert all(any((a, b, set(c)) == comp for a, b, c in chains) for comp in actual_components)

    source = (LEAN/'HexagonalPatchBoundaryObstruction.lean').read_text()
    geom = (LEAN/'HexagonalPatchBoundaryGeometry.lean').read_text()
    assert vector(source, 'internalEnds') == [v for e in edges for v in e]
    for name, values in (('portVertex', owners), ('initialAssignment', initial), ('otherAssignment', other)):
        assert vector(source, name) == values
    chain_block = re.search(r'def chainData[^\n]*:=\s*(.*?)\n\ndef row', source, re.S)[1]
    assert list(map(int, re.findall(r'\d+', chain_block))) == [
        v for a, b, chain in chains for v in [a, b]+chain]
    label = [next(i for i, face in enumerate(faces) if d in face) for d in range(60)]
    positions = [faces[label[d]].index(d) for d in range(60)]
    for name, values in (('alphaFun', alpha), ('rhoFun', rho), ('rhoInv', [rho.index(i) for i in range(60)]),
                         ('faceLabel', label), ('faceRoot', [f[0] for f in faces]),
                         ('facePosition', positions), ('parent', parent), ('depth', depth),
                         ('outerWalk', outer), ('portSlot', slots), ('bipartition', tags)):
        assert vector(geom, name) == values
    return {
        'input_sha256': hashlib.sha256(INPUT.read_bytes()).hexdigest(),
        'lean_sha256': {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in (
            LEAN/'HexagonalPatchBoundaryObstruction.lean', LEAN/'HexagonalPatchBoundaryGeometry.lean')},
        'retained_vertices': 24, 'internal_edges': 30, 'dangling_ports': 12,
        'bounded_face_lengths': [6]*7, 'outer_face_length': 18,
        'straight_line_integer_embedding': True, 'connected': True, 'bipartite': True,
        'complete_cubic_stars': True, 'ports_in_actual_outer_order': True,
        'proper_fields': 2, 'same_boundary_word': initial[30:],
        'initial_maximal_bichromatic_components': 12,
        'initial_closed_bichromatic_components': 0,
        'component_chain_lengths': [len(c[2]) for c in chains],
        'rejected_claim': 'Hexagonal plane cubic open patches mix by boundary-fixed Kempe steps.',
        'history_length_bound': None,
        'an_unrestricted_L0_counterexample': False,
        'scope': 'Independent program replay; kernel theorems are in the two named Lean modules.',
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true', help='Compare with the saved replay receipt.')
    args = parser.parse_args()
    result = replay()
    if args.check:
        assert result == json.loads(RECEIPT.read_text()), 'Saved replay receipt differs.'
    else:
        RECEIPT.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({k: result[k] for k in (
        'retained_vertices', 'internal_edges', 'dangling_ports',
        'initial_maximal_bichromatic_components', 'initial_closed_bichromatic_components',
        'an_unrestricted_L0_counterexample')}, sort_keys=True))


if __name__ == '__main__':
    main()
