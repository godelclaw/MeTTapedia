#!/usr/bin/env python3
"""Replay joint paired-fan reconstruction and its two embedded consumers.

The uniform path criterion, one-hat reconstruction and majority selection
are Lean theorems. This program independently checks their displayed graph
instances, actual exterior components and exact whole-field reconstruction.
It does not establish the remaining fan branches or remove a certificate.
"""

from argparse import ArgumentParser
from hashlib import sha256
from itertools import product
from pathlib import Path
import json

from audit_capped_triangle_strip import from_faces
from audit_joint_component_update import rotation, vector
from bounded_fan_geometry import geometry, extend, colour_boundary


if not __debug__:
    raise SystemExit('Run without optimization: assertions are audit checks.')


def source_field(pairs):
    result = {0: 2, 1: 1, 2: 2}
    for i in range(pairs):
        result[3 + 2*i], result[4 + 2*i] = 0, 3
    result[2*pairs + 3] = 0
    return result


def reset_path(hub, start, finish, blocked):
    """One coupled witness, using the proved reset construction."""
    out, prior = [], start
    for q in blocked:
        right = min(set(range(4)) - {hub, q, finish}) if prior == q else prior
        left = min(set(range(4)) - {hub, q, right})
        assert left != prior and left != right
        assert hub not in (left, right) and q not in (left, right)
        out.extend((left, right))
        prior = right
    assert prior != finish
    return out


def expected_sphere(pairs, divided):
    fan = geometry(2*pairs + 3)
    ring = 2*pairs + 4
    faces = fan['faces'][:-1] + [[0, ring-1, 1], [1, 3, 2]]
    faces += [[1, v+1, v] for v in range(3, ring-1)]
    if divided:
        fresh, replaced = 4*pairs + 5, 0
        result = []
        for face in faces:
            if 1 in face and 7 in face:
                i = face.index(1)
                a, b = face[(i+1) % 3], face[(i+2) % 3]
                if a == 7:
                    result.extend([[1, fresh, b], [fresh, 7, b]])
                else:
                    assert b == 7
                    result.extend([[1, a, fresh], [fresh, a, 7]])
                replaced += 1
            else:
                result.append(face)
        assert replaced == 2
        faces = result
    return fan, from_faces(faces, faces[-1][::-1])


def consumer(source, namespace, pairs, divided):
    section = source.split('namespace ' + namespace, 1)[1].split('end ' + namespace, 1)[0]
    rows = vector(section, 'stars')
    exterior_rows = vector(section, 'exteriorStars')
    fan, sphere = expected_sphere(pairs, divided)
    assert rows == [sphere['stars'][v] for v in range(len(rows))]
    core = set(fan['core'])
    outside = sorted(set(range(len(rows))) - core)
    assert exterior_rows == [[outside.index(w) for w in rows[v] if w in outside]
                             for v in outside]
    values = source_field(pairs)
    if divided:
        values[len(rows)-1] = 2
    assert set(values) == set(outside)
    assert all(values[v] != values[w] for v in outside for w in rows[v] if w in values)
    assert extend(sphere, values) is None
    root, pair = (7, (0, 1)) if divided else (4, (3, 2))
    selected, todo = {root}, [root]
    while todo:
        for w in rows[todo.pop()]:
            if w in values and values[w] in pair and w not in selected:
                selected.add(w)
                todo.append(w)
    assert selected == {root}
    changed = values | {root: pair[1]}
    assert all(changed[v] != changed[w] for v in outside for w in rows[v] if w in changed)
    if divided:
        j = 2
        petals = []
        for i in range(pairs):
            petals.extend((1 if i < j else 0 if i == j else 2,
                           2 if i < j else 1))
        hub = 3
    else:
        petals = reset_path(0, changed[2], changed[0],
                            [changed[4 + 2*i] for i in range(pairs)])
        hub = 0
    full = changed | {fan['hub']: hub} | dict(zip(fan['petals'], petals))
    assert set(full) == set(range(len(rows)))
    assert all(full[v] != full[w] for v, ns in enumerate(rows) for w in ns)
    assert all(full[v] == changed[v] for v in outside)
    assert len(rows[fan['hub']]) == 2*pairs + 3
    assert all(len(rows[v]) == 5 for v in fan['petals'])
    return dict(name=namespace, sphere=rotation(rows), hub_degree=2*pairs + 3,
                petal_pairs=pairs, exterior_vertices=len(outside),
                initial_direct_extension=False, switch_pair=list(pair),
                actual_component=[root], final_whole_field_proper=True,
                same_complete_exterior=True, mechanism='one hat' if divided else 'one free port')


def formula_controls():
    counts = []
    for pairs in (2, 3, 4):
        graph = geometry(2*pairs + 3)
        checked = 0
        for finish in (2, 3):
            for q in product((1, 2, 3), repeat=pairs):
                boundary = [2, 1, finish]
                for colour in q:
                    boundary.extend((0, colour))
                boundary.append(0)
                expected = finish != 2 or 2 in q
                full = extend(graph, dict(enumerate(boundary)))
                assert (full is not None) == expected
                if expected:
                    colours = reset_path(0, finish, 2, q)
                    witness = dict(enumerate(boundary)) | {graph['hub']: 0}
                    witness.update(zip(graph['petals'], colours))
                    assert all(witness[v] != witness[w]
                               for v, ns in graph['adjacency'].items() for w in ns)
                checked += 1
        counts.append(dict(hub_degree=2*pairs + 3, complete_source_fields=checked))
    return counts


def mixed_preparation_obstruction():
    """One fixed source and three independently hostile current matchings."""
    graph = geometry(9)
    word = (3, 3, 2, 1, 1, 1, 1, 3, 3, 2)
    majority = (3, 3, 2, 3, 3, 3, 3, 3, 3, 2)
    def normal(values):
        names = {}
        return tuple(names.setdefault(c, len(names)+1) for c in values)
    blockers = [((1, 2), ((2, 3), (4, 5), (6, 9))),
                ((1, 3), ((0, 1), (3, 4), (5, 8), (6, 7))),
                ((2, 3), ((0, 1), (2, 7), (8, 9)))]
    responses = 0
    for pair, matching in blockers:
        assert sorted(v for edge in matching for v in edge) == [
            i for i, c in enumerate(word) if c in pair]
        for a, b in matching:
            for x, y in matching:
                assert not (a < x < b < y or x < a < y < b)
        for choices in product((False, True), repeat=len(matching)):
            changed = list(word)
            for flip, (a, b) in zip(choices, matching):
                if flip:
                    changed[a] ^= pair[0] ^ pair[1]
                    changed[b] ^= pair[0] ^ pair[1]
            assert normal(changed) != normal(majority)
            assert extend(graph, colour_boundary(graph['ring'], changed)) is None
            responses += 1
    return dict(hub_degree=9, free_colours=[1, 1, 3], word=word,
                matchings=[dict(pair=p, matching=m) for p, m in blockers],
                all_batch_responses_checked=responses,
                failed_implication='Some colour pair has a batch reaching direct extension '
                                   'or the proved branch for every noncrossing matching of that pair.',
                scope='Separate hostile pair matchings; no common physical trapped '
                      'exterior, full fan-repair refutation or longer-strategy claim.')


def physical_mixed_obstruction():
    """A fixed spherical witness to failure of the stated one-phase operation."""
    fan = geometry(9)
    cap = [[0, 8, 1], [0, 9, 8], [8, 2, 1], [8, 6, 2],
           [8, 7, 6], [6, 5, 2], [5, 4, 2], [4, 3, 2]]
    faces = fan['faces'][:-1] + cap
    sphere = from_faces(faces, faces[-1][::-1])
    rows = [sphere['stars'][v] for v in range(len(sphere['stars']))]
    initial = {0: 2, 1: 1, 2: 2, 3: 0, 4: 1, 5: 0, 6: 1, 7: 0, 8: 3, 9: 0}
    H = {v: set(rows[v]) & set(initial) for v in initial}
    majority = (3, 3, 2, 3, 3, 3, 3, 3, 3, 2)
    def normal(values):
        names = {}
        return tuple(names.setdefault(c, len(names)+1) for c in values)
    assert all(initial[u] != initial[v] for u in H for v in H[u])
    assert extend(sphere, initial) is None
    controls = []
    for delta in (1, 2, 3):
        unseen, parts = set(initial), []
        while unseen:
            root = min(unseen)
            selected, todo = {root}, [root]
            unseen.remove(root)
            while todo:
                u = todo.pop()
                for v in H[u] & unseen:
                    if initial[u] ^ initial[v] == delta:
                        unseen.remove(v)
                        selected.add(v)
                        todo.append(v)
            parts.append(selected)
        count = 0
        for choices in product((False, True), repeat=len(parts)):
            changed = dict(initial)
            for flip, part in zip(choices, parts):
                if flip:
                    for v in part:
                        changed[v] ^= delta
            assert all(changed[u] != changed[v] for u in H for v in H[u])
            word = tuple(changed[i] ^ changed[(i+1) % 10] for i in range(10))
            assert normal(word) != normal(majority)
            assert extend(sphere, changed) is None
            count += 1
        controls.append(dict(xor_difference=delta, components=[sorted(p) for p in parts],
                             all_batches_checked=count))
    assert sum(c['all_batches_checked'] for c in controls) == 64
    return dict(status='PROGRAM_CHECKED_PHYSICAL_ONE_PHASE_OBSTRUCTION',
                sphere=rotation(rows), cap_triangles=cap,
                initial_exterior=[initial[v] for v in range(10)], controls=controls,
                failed_operation='For one fixed nonzero colour difference, translate any '
                                 'union of actual components of the edges having that difference.',
                scope='Every such one-phase update misses both direct extension and the '
                      'proved majority branch. This includes a batch for any single vertex '
                      'colour pair. No full Kempe-class obstruction, impossibility of longer '
                      'strategies or fan-irreducibility claim follows. Its minimum degree is '
                      'three, so this is not a minimal-counterexample obstruction. The fixture is program '
                      'checked; the two positive native consumers are Lean checked.')


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--kernel-report', type=Path)
    args = parser.parse_args()
    repo = Path(__file__).resolve().parents[3]
    directory = repo / 'lean/fourcolor-classical/MettapediaFourColor'
    source = (directory / 'FanReconstructionNative.lean').read_text()
    consumers = [consumer(source, 'Nine', 3, False), consumer(source, 'Eleven', 4, True)]
    modules = ['FanDominoRepair', 'PairedFanReconstruction', 'FanSingleHatRepair',
               'FanMajorityBranch', 'FanReconstructionNative', 'FanReconstructionAudit']
    result = dict(status='EXACT_JOINT_PAIRED_FAN_RECONSTRUCTION_REPLAY',
                  source_sha256={name: sha256((directory / (name+'.lean')).read_bytes()).hexdigest()
                                 for name in modules},
                  consumers=consumers, formula_controls=formula_controls(),
                  mixed_preparation_obstruction=mixed_preparation_obstruction(),
                  physical_mixed_preparation=physical_mixed_obstruction(),
                  shared_laws=dict(path='arbitrary positive number of petal pairs',
                                   majority_branch='any positive number of pairs; '
                                                   'all free ports in the fourth colour',
                                   width_bound=None, colouring_answer_tables=False),
                  new_original_certificate_removals=0,
                  complete_assembly=dict(coverage_entries=633, original_certificates=533, rules=32),
                  scope='Lean proves the uniform path criterion, complete exterior transport, '
                        'single-hat reconstruction and one majority-supplied repair branch. '
                        'Mixed free-port colours, the middle-colour branch, even-degree fans, '
                        'ambient quotient admissibility and a full fan oracle remain open.')
    if args.kernel_report:
        report = json.loads(args.kernel_report.read_text())
        assert report['completed']
        assert [item['module'] for item in report['modules']] == ['MettapediaFourColor.'+n for n in modules]
        result['kernel'] = [{k: item[k] for k in ('module', 'source_sha256', 'olean_sha256',
                                                'olean_bytes', 'frontend_wall_seconds')}
                            for item in report['modules']]
        assert all(item['source_sha256'] == result['source_sha256'][name]
                   for item, name in zip(report['modules'], modules))
    text = json.dumps(result, indent=2) + '\n'
    if args.output:
        args.output.write_text(text)
    print(text, end='')


if __name__ == '__main__':
    main()
