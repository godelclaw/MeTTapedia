#!/usr/bin/env python3
"""Check the uniform middle proof receipt and regenerate its geometric inputs."""
from argparse import ArgumentParser
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

from audit_fan_paired_fold import artifacts, PRESERVED, HERE, SOURCE, digest
from bounded_fan_geometry import geometry
from generate_fan_middle_inputs import constructor


MODULES = ['MiddleFrontierWitness', 'FanMiddleConstruction', 'FanMiddleCycle',
           'FanMiddleInitial', 'FanMiddleRepair', 'FanMiddleGlue', 'FanMiddleNative',
           'FanMiddleNativeConsumers', 'FanMiddleRepairAudit']


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--kernel-report', type=Path, required=True)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit('Run without optimization: assertions validate the receipt.')
    report = json.loads(args.kernel_report.read_text())
    assert report['completed'] and not report['native_code_generation']
    assert report['reference_revision'] == '3db71e0a786a1f19be04c5266fe3d06fed216885'
    assert [r['module'] for r in report['modules']] == ['MettapediaFourColor.'+m for m in MODULES]
    artifacts(report['modules'])
    for name in MODULES:
        log = (args.kernel_report.parent/(name+'.log')).read_text()
        assert 'warning:' not in log and 'error:' not in log, name
    log = (args.kernel_report.parent/'FanMiddleRepairAudit.log').read_text()
    audited = re.search(r'Uniform fan middle: (\d+) roots;\s*(\d+) declarations;', log)
    assert audited and int(audited[1]) == 41
    assert 'zero original certificates or complete endpoints' in log

    with TemporaryDirectory() as directory:
        generated = Path(directory)/'FanMiddleNative.lean'
        subprocess.run([sys.executable, str(HERE/'generate_fan_middle_inputs.py'),
                        '--output', str(generated)], check=True)
        assert generated.read_bytes() == (SOURCE/'FanMiddleNative.lean').read_bytes()

    cases = []
    for m in range(3, 8):
        d = m+4
        g = geometry(d, 1)
        far = d-2
        labels = {2: 0, far: 0, g['hub']: m, g['petals'][-2]: 2*m}
        labels.update({v: i+1 for i, v in enumerate(range(3, far))})
        labels.update({v: m+1+i for i, v in enumerate(g['petals'][:-2])})
        observed = {tuple(sorted((labels[a], labels[b])))
                    for a in labels for b in g['adjacency'][a]
                    if b in labels and labels[a] != labels[b]}
        assert observed == constructor(m)
        assert len(observed) == 3*(2*m+1)-m-3
        cases.append(dict(hub_degree=d, middle_ring=m, auxiliary_vertices=2*m+1,
                          target_vertices=len(g['adjacency']),
                          exact_auxiliary_adjacency=True, ordered_boundary=True,
                          four_neighbour_insertions=m-1))

    preserved = set()
    for receipt in PRESERVED+['fan-paired-fold-measurements.json']:
        previous = json.loads((HERE/receipt).read_text())
        preserved |= artifacts(previous.get('modules', previous.get('kernel', [])))
    result = dict(status='LEAN_UNIFORM_MIDDLE_REPAIR_WITH_NATIVE_FAN_CONSUMERS',
        modules=report['modules'], audit_script_sha256=digest(Path(__file__)),
        generator_sha256=digest(HERE/'generate_fan_middle_inputs.py'),
        audit=dict(roots=int(audited[1]), declarations=int(audited[2]),
                   allowed_axioms=['propext', 'Classical.choice', 'Quot.sound'],
                   original_configuration_certificates=0, completed_endpoints=0),
        uniform_domain='Every auxiliary middle length m >= 3, built from its cycle '
            'and a leaf by m-1 four-neighbour insertions and one three-neighbour cap.',
        retained_information='One original joint boundary predicate through all '
            'insertions, one complete graph colouring, and one affine alignment '
            'of the entire middle to the fixed cap triangle.',
        native_geometry=cases,
        spherical_consumers=dict(hub_degrees=[7, 8],
            scope='Exact local fan disks in two supplied spherical triangulations. '
            'They are not induced subgraphs: exterior boundary chords remain '
            'constraints of the joint outside relation.'),
        preserved_assembly=dict(coverage_entries=633, retained_original_certificates=529,
                               discharging_rules=32,
                               matched_earlier_artifact_pairs=len(preserved)),
        new_oracles=0, additional_original_certificates_removed=0,
        new_colouring_tables=0, kernel_seconds_saved_credited=0,
        remaining='The original fan bad class is not proved to conserve the middle '
            'sum. This auxiliary repair does not prove that upper-containment '
            'claim, full ambient fan reducibility, or an additional strict native reduction.')
    text = json.dumps(result, indent=2)+'\n'
    if args.output:
        args.output.write_text(text)
    print(text, end='')


if __name__ == '__main__':
    main()
