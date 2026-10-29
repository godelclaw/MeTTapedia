#!/usr/bin/env python3
"""Check the native fan reduction and its exact complete-proof replacement.

Lean supplies the universal geometry, physical repair and dependency audit.
The independent program replays the existing native sphere, retained-dart
quotient and full colouring, then checks the fresh kernel artifacts and the
guarded classical-checker receipt. Original software remains external.
"""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import json

from audit_winn_literal_fan_quotient import control as quotient_control, orbits
from audit_winn_native_fan_model import control as model_control
from audit_winn_mixed_pair_repair import family

if not __debug__:
    raise SystemExit('Run without optimization: assertions validate the audit.')

MODULES = ['GraphRotationTransport', 'ReferenceFanSevenExclusion', 'R024FanQuiz',
           'R024FanRecognition', 'ReferenceFanSevenAudit', 'FanCatalogueResidual',
           'FanCatalogueSound', 'FanComplete', 'FanCompleteAudit']
REVISION = '3db71e0a786a1f19be04c5266fe3d06fed216885'
HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
SOURCES = REPO/'lean/fourcolor-classical/MettapediaFourColor'
LIBRARY = SOURCES.parent/'.lake/build/lib/lean'


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def artifacts(rows):
    for row in rows:
        relative = row['module'].replace('.', '/')
        assert digest(SOURCES.parent/(relative+'.lean')) == row['source_sha256'], relative
        assert digest(LIBRARY/(relative+'.olean')) == row['olean_sha256'], relative
        assert (LIBRARY/(relative+'.olean')).stat().st_size == row['olean_bytes'], relative
    return len(rows)


def rotation_control(source):
    stars = family(source, 'nativeStars', 2)
    outside = sorted(set(range(len(stars))) - {8, 9, 10, 11, 12})
    image = outside + [8, 9, 10, 11, 12]
    inverse = {v: i for i, v in enumerate(image)}
    pulled = [[inverse[w] for w in stars[v]] for v in image]
    darts = {(v, w) for v, ns in enumerate(pulled) for w in ns}
    send = lambda d: (image[d[0]], image[d[1]])
    vertex = lambda ns, d: (d[0], ns[d[0]][(ns[d[0]].index(d[1])+1) % len(ns[d[0]])])
    face = lambda ns, d: vertex(ns, d[::-1])
    for d in darts:
        assert send(d[::-1]) == send(d)[::-1]
        assert send(vertex(pulled, d)) == vertex(stars, send(d))
        assert send(face(pulled, d)) == face(stars, send(d))
        assert face(pulled, face(pulled, face(pulled, d))) == d
    cycles = orbits({d: vertex(pulled, d) for d in darts})
    faces = orbits({d: face(pulled, d) for d in darts})
    assert len(cycles) == len(stars) and len(stars)-len(darts)//2+len(faces) == 2
    assert len(darts) == 144 and all(len(c) == 3 for c in faces)
    return dict(vertices=len(stars), actual_darts=len(darts), triangular_faces=len(faces),
                vertex_cycles=len(cycles), euler=2, exact_dart_equivalence=True,
                reversal_preserved=True, original_ordered_rotation_preserved=True,
                original_face_steps_preserved=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--kernel-report', type=Path, required=True)
    parser.add_argument('--oracle-report', type=Path,
                        default=HERE/'native-fan7-oracle-measurements.json')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    report = json.loads(args.kernel_report.read_text())
    assert report['completed'] and not report['native_code_generation']
    assert report['reference_revision'] == REVISION
    assert [r['module'] for r in report['modules']] == ['MettapediaFourColor.'+m for m in MODULES]
    assert all(r['exit_code'] == 0 for r in report['modules'])
    artifacts(report['modules'])
    prior = json.loads((HERE/'skeleton-degree-assembly-measurements.json').read_text())
    prior_count = artifacts(prior['modules'])
    native = json.loads((HERE/'winn-native-fan-model-measurements.json').read_text())
    native_count = artifacts(native['kernel'])
    log = (args.kernel_report.parent/'FanCompleteAudit.log').read_text()
    marker = 'FAN_COMPLETE_AUDIT '
    endpoints = [json.loads(line.split(marker,1)[1]) for line in log.splitlines() if marker in line]
    assert len(endpoints) == 4 and len({r['root'] for r in endpoints}) == 4
    assert {r['root'] for r in endpoints} == {
        'FourColor.FanComplete.'+name for name in ['fourColorTheorem',
            'colorable_of_planeDrawing', 'supported_source_construction', 'supported_source_sweep']}
    for row in endpoints:
        assert row['baseline_original_certificates'] == 533
        assert row['retained_original_certificates'] == 532
        assert row['removed_original_roots'] == ['FourColor.Bulk.Cfg023.reducible']
        assert row['new_original_roots'] == []
    oracle = json.loads(args.oracle_report.read_text())
    assert oracle['script_sha256'] == digest(HERE/'measure_native_fan7_oracle.py')
    assert oracle['sole_match_certificates_fully_discharged'] == [24]
    assert oracle['R024_sole_inputs'] == oracle['R024_sole_inputs_closed'] == 1677
    assert oracle['totals']['baseline_visits'] == 190147
    assert oracle['all_core_degrees_fixed']
    assert [r['hub'] for r in oracle['replays']] == list(range(7,12))
    assert all(r['exit_code'] == 0 and r['verified_marker'] for r in oracle['replays'])
    assert not oracle['oracles_disabled_control']['verified_marker']
    mixed = (SOURCES/'FanMixedPairNative.lean').read_text()
    result = dict(status='NATIVE_DEGREE_SEVEN_FAN_COMPLETE_ASSEMBLY_AUDITED',
        reference_revision=REVISION, completed=True, native_code_generation=False,
        modules=report['modules'], complete_endpoint_audits=endpoints,
        native_model_preserved_artifacts=native_count, skeleton_preserved_artifacts=prior_count,
        fixed_native_model=model_control(mixed), fixed_rotation=rotation_control(mixed),
        fixed_quotient_and_complete_field=quotient_control(mixed,2),
        baseline_original_certificates=533, retained_original_certificates=532,
        additional_original_certificate_removals=1,
        removed_original_roots=['FourColor.Bulk.Cfg023.reducible'],
        new_original_roots=[], original_certificates_removed_since_628=96,
        coverage_entries=633, published_rules=32, new_colouring_tables=False,
        physical_component_exchanges_bound=6,
        theorem_scope='A reference minimal counterexample cannot have a degree-seven '
            'hub with four consecutive degree-five neighbours. The other three rim '
            'degrees have no upper bound. Actual geometry supplies one planar smaller '
            'map with strict original-dart descent, and every complete smaller-map '
            'colouring reconstructs a whole native colouring through shared actual '
            'exterior components.',
        oracle_receipt_sha256=digest(args.oracle_report),
        oracle_scope='Program replay of unchanged pinned presentations for hubs 7--11; '
            '23,021 residual visits match the fixed-degree fan and all 1,677 sole-match '
            'R024 inputs close. Certificate-removal credit comes from the Lean assembly.',
        kernel_seconds_saved_credited=0, certificate_bytes_saved_credited=0,
        replay_scope='Fresh nine-leaf kernel replay against pinned prepared reference '
            'artifacts, with preserved skeleton and native-model artifact hashes. '
            'The original 633 certificates are not rebuilt from source here.',
        remaining='The other hub degrees, one-six fan variants, full ambient strip '
            'finishing and compact universal coverage remain open.')
    text = json.dumps(result,indent=2)+'\n'
    if args.output:
        args.output.write_text(text)
    print(text,end='')


if __name__ == '__main__':
    main()
