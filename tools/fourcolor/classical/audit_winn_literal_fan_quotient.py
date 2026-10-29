#!/usr/bin/env python3
"""Replay literal fan contraction, retained maps and whole-field repair.

The universal interpretation and repair are Lean theorems. These three
existing native spheres independently check the actual cluster, connected
complement, retained permutations, exact quotient labels, strict counts
and nonempty smaller-map colouring witnesses. No new exterior is searched.
"""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import json

from audit_joint_component_update import rotation
from audit_winn_mixed_pair_repair import family
from audit_winn_seven_source_repair import strategy
from bounded_fan_geometry import geometry, extend

if not __debug__:
    raise SystemExit('Run without optimization: assertions are audit checks.')

MODULES = ['FanSevenQuotient', 'FanSevenCarrierRepair',
           'FanSevenQuotientNative', 'FanSevenQuotientAudit']
CLUSTER = {3, 5, 7, 8, 9, 10, 11, 12}


def orbits(permutation):
    unseen, result = set(permutation), []
    assert set(permutation.values()) == unseen
    while unseen:
        start = min(unseen)
        current, block = start, []
        while current not in block:
            block.append(current)
            unseen.remove(current)
            current = permutation[current]
        assert current == start
        result.append(block)
    return result


def control(source, j):
    stars = family(source, 'nativeStars', j)
    exterior = family(source, 'exteriorStars', j)
    initial = dict(enumerate(family(source, 'initialValue', j)))
    info = rotation(stars)
    fan = geometry(7)
    outside = sorted(set(range(len(stars))) - set(fan['core']))
    retained = set(range(len(stars))) - CLUSTER
    assert CLUSTER == set(fan['core']) | {3, 5, 7}
    assert all(w not in stars[v] for v in (3, 5, 7) for w in (3, 5, 7))
    seen, todo = {min(retained)}, [min(retained)]
    while todo:
        for v in set(stars[todo.pop()]) & retained - seen:
            seen.add(v)
            todo.append(v)
    assert seen == retained
    q = lambda v: -1 if v in CLUSTER else v
    darts = {(v, w) for v, ns in enumerate(stars) for w in ns}
    kept = {d for d in darts if q(d[0]) != q(d[1])}
    assert len(kept) < len(darts)
    face = lambda d: (d[1], stars[d[1]][(stars[d[1]].index(d[0])+1) % len(stars[d[1]])])
    faces = {}
    for d in kept:
        current = face(d)
        while current not in kept:
            current = face(current)
        faces[d] = current
    inverse_face = {v: k for k, v in faces.items()}
    edges = {d: d[::-1] for d in kept}
    nodes = {d: edges[inverse_face[d]] for d in kept}
    node_orbits, face_orbits, edge_orbits = [orbits(p) for p in (nodes, faces, edges)]
    assert len(node_orbits) - len(edge_orbits) + len(face_orbits) == 2
    assert all(len(block) <= 3 for block in face_orbits)
    assert all(len(block) == 2 for block in edge_orbits)
    labels = [q(block[0][0]) for block in node_orbits]
    assert sorted(labels) == [-1] + sorted(retained)
    assert all(all(q(d[0]) == label for d in block)
               for label, block in zip(labels, node_orbits))
    assert len(kept) == (122 if j == 2 else 44)
    assert len(darts) == (144 if j == 2 else 66)
    assert len(node_orbits) == (19 if j == 2 else 6)
    source_field = {-1: 0} | {v: initial[outside.index(v)] for v in retained}
    assert all(source_field[q(u)] != source_field[q(v)] for u, v in kept)
    carrier_field = {d: source_field[q(d[0])] for d in kept}
    assert all(carrier_field[d] == carrier_field[nodes[d]] and
               carrier_field[d] != carrier_field[edges[d]] for d in kept)
    readback = {i: source_field[q(v)] for i, v in enumerate(outside)}
    assert readback == initial
    H = {v: set(ns) for v, ns in enumerate(exterior)}
    final, history, branch = strategy(H, readback)
    core = extend(fan, {v: final[v] for v in range(8)})
    assert core is not None
    whole = {outside[v]: c for v, c in final.items()} | {v: core[v] for v in fan['core']}
    assert set(whole) == set(range(len(stars)))
    assert all(whole[v] != whole[w] for v, ns in enumerate(stars) for w in ns)
    assert all(whole[outside[v]] == final[v] for v in H)
    return dict(native=info, contracted_vertices=sorted(CLUSTER),
                retained_darts=len(kept), quotient_vertices=len(node_orbits),
                carrier_faces=len(face_orbits), carrier_euler=2,
                retained_complement_connected=True, exact_node_labels=True,
                actual_smaller_field_proper=True, source_readback_exact=True,
                actual_exchanges=len(history), branch=branch,
                same_complete_exterior=True, complete_native_field_proper=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--kernel-report', type=Path)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    repo = Path(__file__).resolve().parents[3]
    directory = repo / 'lean/fourcolor-classical/MettapediaFourColor'
    mixed = (directory/'FanMixedPairNative.lean').read_text()
    result = dict(status='LITERAL_FAN_QUOTIENT_WITH_PLANAR_NATIVE_CONSUMERS',
        source_sha256={m: sha256((directory/(m+'.lean')).read_bytes()).hexdigest() for m in MODULES},
        native_input_sha256=sha256(mixed.encode()).hexdigest(),
        theorem_scope='Every complete colouring of the literal eight-vertex contraction '
                      'supplies the physical degree-seven fan repair. A connected retained '
                      'complement gives a planar faithful carrier with strict actual dart '
                      'descent. Every proper carrier colouring is retained in one quotient '
                      'witness; up to six actual exterior exchanges reconstruct the target.',
        fixed_controls=[control(mixed, j) for j in range(3)],
        auxiliary_cone_read=False, new_colouring_tables=False,
        new_original_certificate_removals=0,
        complete_assembly=dict(coverage_entries=633, original_certificates=533, rules=32),
        remaining='Supply the connected complement and exact fan-model interpretation '
                  'for every admitted native occurrence; consume full minimality and audit '
                  'the certificate replacement. Higher degrees and one-six variants remain open.')
    if args.kernel_report:
        report = json.loads(args.kernel_report.read_text())
        assert report['completed']
        assert [row['module'] for row in report['modules']] == ['MettapediaFourColor.'+m for m in MODULES]
        assert all(row['exit_code'] == 0 and row['source_sha256'] == result['source_sha256'][m]
                   for row, m in zip(report['modules'], MODULES))
        for row, m in zip(report['modules'], MODULES):
            compiled = directory.parent/'.lake/build/lib/lean/MettapediaFourColor'/(m+'.olean')
            assert sha256(compiled.read_bytes()).hexdigest() == row['olean_sha256']
        result['kernel'] = [{k: row[k] for k in ('module', 'source_sha256', 'olean_sha256',
                           'olean_bytes', 'frontend_wall_seconds')} for row in report['modules']]
    text = json.dumps(result, indent=2)+'\n'
    if args.output:
        args.output.write_text(text)
    print(text, end='')


if __name__ == '__main__':
    main()
