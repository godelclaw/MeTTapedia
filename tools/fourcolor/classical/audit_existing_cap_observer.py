#!/usr/bin/env python3
"""Replay the existing-cap closure counterexample and the scoped flip tests."""
from argparse import ArgumentParser
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

from audit_fan_paired_fold import artifacts, PRESERVED, HERE, digest

MODULES = ['ExistingCapObserverObstruction', 'ExistingCapObserverAudit']


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--kernel-report', type=Path, required=True)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit('Run without optimization: assertions validate the replay.')
    report = json.loads(args.kernel_report.read_text())
    assert report['completed'] and not report['native_code_generation']
    assert report['reference_revision'] == '3db71e0a786a1f19be04c5266fe3d06fed216885'
    assert [r['module'] for r in report['modules']] == ['MettapediaFourColor.'+m for m in MODULES]
    artifacts(report['modules'])
    for name in MODULES:
        log = (args.kernel_report.parent/(name+'.log')).read_text()
        assert 'warning:' not in log and 'error:' not in log, name
    log = (args.kernel_report.parent/'ExistingCapObserverAudit.log').read_text()
    audited = re.search(r'Existing cap observer: (\d+) roots;\s*(\d+) declarations;', log)
    assert audited and int(audited[1]) == 16
    assert 'zero original certificates or complete endpoints' in log
    with TemporaryDirectory() as directory:
        replay = Path(directory)/'flip.json'
        subprocess.run([sys.executable, str(HERE/'probe_fan_final_flip.py'),
                        '--output', str(replay)], stdout=subprocess.DEVNULL, check=True)
        assert replay.read_bytes() == (HERE/'fan-final-flip-probe.json').read_bytes()
    flip = json.loads((HERE/'fan-final-flip-probe.json').read_text())
    assert [r['source_supported_bad_orbits'] for r in flip['local']] == [24, 48]
    assert [r['smaller_vertices'] for r in flip['geometry']] == [12, 13, 14, 15, 16]
    assert all(r['exact_minor'] and r['exact_adjacency'] for r in flip['geometry'])
    preserved = set()
    for name in PRESERVED+['fan-paired-fold-measurements.json', 'fan-middle-repair-measurements.json']:
        old = json.loads((HERE/name).read_text())
        preserved |= artifacts(old.get('modules', old.get('kernel', [])))
    result = dict(status='LEAN_ACTUAL_PLANAR_OBSERVATION_REFINEMENT_COUNTEREXAMPLE',
        modules=report['modules'], audit_script_sha256=digest(Path(__file__)),
        probe_sha256=digest(HERE/'probe_fan_final_flip.py'),
        probe_result_sha256=digest(HERE/'fan-final-flip-probe.json'),
        audit=dict(roots=int(audited[1]), declarations=int(audited[2]),
                   allowed_axioms=['propext', 'Classical.choice', 'Quot.sound'],
                   original_configuration_certificates=0, completed_endpoints=0),
        kernel_result=dict(vertices=4, darts=12, connected=True, spherical=True,
            triangle_face_order=[0, 1, 3], nonfacial_cycle_order=[0, 1, 2, 3],
            whole_colouring=[0, 2, 1, 3], initial_refined_trace=[2, 3, 2, 3],
            forced_response_alternatives=[[2, 2, 3, 3], [2, 3, 3, 2]],
            result='The face observation is Kempe-closed. Its nonfacial four-port '
                'refinement is not, despite retaining the same entire graph and colourings.'),
        program_scope='The five fan construction/minor checks and two local flip '
            'obstructions are independent program evidence. The local closed '
            'obstructions are not asserted to be physical exterior classes.',
        preserved_assembly=dict(coverage_entries=633, retained_original_certificates=529,
                               discharging_rules=32, matched_earlier_artifact_pairs=len(preserved)),
        new_oracles=0, additional_original_certificates_removed=0,
        new_colouring_tables=0, kernel_seconds_saved_credited=0,
        remaining='Universal ambient fan repair is open. A final-flip proof needs '
            'the actual joint source context and valid boundary geometry; '
            'closure of a shorter observation alone does not supply it.')
    text = json.dumps(result, indent=2)+'\n'
    if args.output:
        args.output.write_text(text)
    print(text, end='')


if __name__ == '__main__':
    main()
