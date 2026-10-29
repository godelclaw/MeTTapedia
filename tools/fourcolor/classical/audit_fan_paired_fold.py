#!/usr/bin/env python3
"""Replay the physical paired-fold obstruction and its Lean dependency audit."""
from argparse import ArgumentParser
from pathlib import Path
import json
import re

from audit_fan_cap_projection import HERE, SOURCE, LIBRARY, digest, paired_fold_control
from audit_winn_end_mixed_repair import literal

if not __debug__:
    raise SystemExit('Run without optimization: assertions validate the replay.')

MODULES = ['FanPairedFoldObstruction', 'FanPairedFoldObstructionAudit']
PRESERVED = ['fan-cap-projection-measurements.json',
    'facial-contract-transport-measurements.json',
    'fan-degree-contract-assembly-measurements.json',
    'native-fan7-assembly-measurements.json', 'skeleton-degree-assembly-measurements.json',
    'winn-native-fan-model-measurements.json', 'fan-tail-reset-measurements.json',
    'fan-inner-hat-measurements.json']


def artifacts(rows):
    names = set()
    for row in rows:
        name = row['module'].split('.')[-1]
        assert row.get('exit_code', 0) == 0
        assert digest(SOURCE/(name+'.lean')) == row['source_sha256'], name
        assert digest(LIBRARY/'MettapediaFourColor'/(name+'.olean')) == row['olean_sha256'], name
        names.add(name)
    return names


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--kernel-report', type=Path, required=True)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    report = json.loads(args.kernel_report.read_text())
    assert report['completed'] and not report['native_code_generation']
    assert report['reference_revision'] == '3db71e0a786a1f19be04c5266fe3d06fed216885'
    assert [r['module'] for r in report['modules']] == ['MettapediaFourColor.'+m for m in MODULES]
    artifacts(report['modules'])
    for name in MODULES:
        log = (args.kernel_report.parent/(name+'.log')).read_text()
        assert 'warning:' not in log and 'error:' not in log, name
    log = (args.kernel_report.parent/'FanPairedFoldObstructionAudit.log').read_text()
    audited = re.search(r'Paired fold obstruction: (\d+) roots;\s*(\d+) declarations;', log)
    assert audited and int(audited[1]) == 37
    assert 'zero original certificates or complete endpoints' in log

    # Tie the public physical fixture to the exact native Lean representations.
    physical = paired_fold_control()
    fixture = json.loads((HERE/'fan-paired-fold-obstruction.json').read_text())
    source = (SOURCE/'FanPairedFoldObstruction.lean').read_text()
    for namespace, key in [('Smaller', 'smaller'), ('Target', 'target')]:
        body = source.split('namespace '+namespace, 1)[1].split('end '+namespace, 1)[0]
        assert literal(body, 'stars') == fixture[key]['stars']
    assert literal(source, 'embed') == fixture['smaller']['vertex_embedding_into_target']
    assert literal(source, 'smallerValues') == fixture['smaller']['whole_colouring']
    assert literal(source, 'firstValues') == fixture['outside']['first']
    assert literal(source, 'repairValues') == fixture['final_whole_target']
    assert literal(source, 'boundaryEmbed') == fixture['smaller']['vertex_embedding_into_target'][:9]

    preserved = set()
    for receipt in PRESERVED:
        old = json.loads((HERE/receipt).read_text())
        preserved |= artifacts(old.get('modules', old.get('kernel', [])))
    physical['lean_proved'] = True
    physical['status'] = 'LEAN_PHYSICAL_COUNTEREXAMPLE_TO_PRESCRIBED_PAIR_FOLD'
    result = dict(status='LEAN_PAIRED_FOLD_OBSTRUCTION_AND_ALTERNATIVE_PHYSICAL_REPAIR',
        modules=report['modules'], audit_script_sha256=digest(Path(__file__)),
        audit=dict(roots=int(audited[1]), declarations=int(audited[2]),
            allowed_axioms=['propext', 'Classical.choice', 'Quot.sound'],
            original_configuration_certificates=0, completed_endpoints=0),
        physical_control=physical,
        nonextension_proof='Six retained boundary colours force the hub and four '
            'successive petals, leaving no colour for the remaining petal. '
            'The contradiction does not inspect the inserted ear colour.',
        alternative_repair='One actual saturated two/three component, vertices 1, 2 and 4, '
            'repairs the same larger map and closes its middle gap.',
        host_scope='Ordinary simple spherical triangulations of minimum degree three. '
            'No internally-six-connected minimal-counterexample host is claimed.',
        preserved_assembly=dict(coverage_entries=633, retained_original_certificates=529,
            discharging_rules=32, matched_earlier_artifact_pairs=len(preserved)),
        new_oracles=0, additional_original_certificates_removed=0,
        new_colouring_tables=0, kernel_seconds_saved_credited=0,
        remaining='The prescribed two-choice lifting implication is refuted. '
            'Uniform upper containment of a persistent bad fan class in the '
            'zero-middle relation, and independent universal fan finishing, remain open.')
    text = json.dumps(result, indent=2)+'\n'
    if args.output:
        args.output.write_text(text)
    print(text, end='')


if __name__ == '__main__':
    main()
