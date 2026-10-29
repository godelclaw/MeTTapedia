#!/usr/bin/env python3
"""Replay native sources and the audit of geometric contraction transport.

The unbounded path law is proved in Lean. These two independent controls
check its displayed spherical graphs, exact single-edge assignments and
failure of reconstruction with the exterior fixed. They do not establish
a universal fan finishing law, a new oracle or a certificate removal.
"""
from argparse import ArgumentParser
from hashlib import sha256
from itertools import product
from pathlib import Path
import json
import re

from audit_joint_component_update import rotation
from audit_winn_end_mixed_repair import literal
from bounded_fan_geometry import geometry

if not __debug__:
    raise SystemExit('Run without optimization: assertions validate the replay.')

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
DIRECTORY = REPO/'lean/fourcolor-classical/MettapediaFourColor'
MODULES = ['FacialContractTransport', 'FacialContractTransportNative',
           'FacialContractTransportAudit']


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def control(source, degree):
    label = 'Degree'+str(degree)
    block = source.split('namespace '+label, 1)[1].split('end '+label, 1)[0]
    stars = literal(block, 'stars')
    values = literal(block, 'sourceValues')
    info = rotation(stars)
    fan = geometry(degree, 1)
    hub, start, endpoint = fan['hub'], fan['petals'][-3], fan['petals'][0]
    path = list(range(start, endpoint-1, -1))
    outside = set(range(len(stars)))-set(path)
    assert len(stars) == len(fan['adjacency'])+2 == len(values)
    assert len(stars[hub]) == degree
    assert all(len(stars[v]) == 5 for v in path)
    assert all(v in stars[u] for u, v in zip(path, path[1:]))
    assert len(path) == len(set(path))
    assert all(set(stars[v]) == ns for v, ns in fan['adjacency'].items()
               if v in fan['core'])
    assert all(ns <= set(stars[v]) for v, ns in fan['adjacency'].items())
    marked = frozenset((hub, start))
    assert all((values[u] == values[v]) == (frozenset((u, v)) == marked)
               for u, ns in enumerate(stars) for v in ns)
    # Only the two or three path vertices vary. Every exterior vertex,
    # including the hub and the two cap apices, retains its actual value.
    tested = 0
    for assignment in product(range(4), repeat=len(path)):
        whole = list(values)
        for v, colour in zip(path, assignment):
            whole[v] = colour
        assert not all(whole[u] != whole[v]
                       for u, ns in enumerate(stars) for v in ns)
        tested += 1
    return dict(label=label, native=info, hub=hub, hub_degree=degree,
        initial_contract_edge=[hub, start], final_contract_edge=[hub, endpoint],
        geometrically_supplied_five_path=path, path_vertex_degrees=[5]*len(path),
        whole_single_edge_assignment=values, retained_exterior=sorted(outside),
        fixed_exterior_assignments_checked=tested,
        fixed_exterior_reconstruction_impossible=True,
        scope='Ordinary spherical triangulation. No internally-six-connected '
              'minimal-counterexample host or trapped Kempe class is claimed.')


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--kernel-report', type=Path, required=True)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    report = json.loads(args.kernel_report.read_text())
    assert report['completed'] and not report['native_code_generation']
    assert report['reference_revision'] == '3db71e0a786a1f19be04c5266fe3d06fed216885'
    assert [row['module'] for row in report['modules']] == [
        'MettapediaFourColor.'+name for name in MODULES]
    library = DIRECTORY.parent/'.lake/build/lib/lean'

    def check_artifacts(rows):
        names = set()
        for row in rows:
            name = row['module'].split('.')[-1]
            if 'exit_code' in row:
                assert row['exit_code'] == 0, name
            assert digest(DIRECTORY/(name+'.lean')) == row['source_sha256'], name
            assert digest(library/'MettapediaFourColor'/(name+'.olean')) == row['olean_sha256'], name
            names.add(name)
        return names

    assert all(row['exit_code'] == 0 for row in report['modules'])
    check_artifacts(report['modules'])
    receipts = ['fan-degree-contract-assembly-measurements.json',
        'native-fan7-assembly-measurements.json', 'skeleton-degree-assembly-measurements.json',
        'winn-native-fan-model-measurements.json', 'fan-tail-reset-measurements.json',
        'fan-inner-hat-measurements.json']
    preserved = set()
    for name in receipts:
        prior = json.loads((HERE/name).read_text())
        preserved |= check_artifacts(prior.get('modules', prior.get('kernel', [])))
    log = (args.kernel_report.parent/'FacialContractTransportAudit.log').read_text()
    match = re.search(r'Contraction transport: 6 structural roots, 2 universal native consumers, '
        r'6 geometry/source/obstruction controls;\s*(\d+) declarations;', log)
    assert match
    assert 'zero original configuration certificates or complete endpoints' in log
    source = (DIRECTORY/'FacialContractTransportNative.lean').read_text()
    result = dict(status='GEOMETRIC_CONTRACT_CHOICE_TRANSPORT_WITH_SHARED_EXTERIOR_HISTORY',
        modules=report['modules'], native_code_generation=False,
        audit_script_sha256=digest(Path(__file__)),
        audit=dict(structural_roots=6, universal_native_consumers=2, controls=6,
            declarations=int(match[1]), allowed_axioms=['propext', 'Classical.choice', 'Quot.sound'],
            original_configuration_dependencies=0),
        theorem_scope='Every actual one-hole field on a supplied spherical facial peeling '
            'reaches either a proper whole colouring or a single-edge contraction at its '
            'degree-five endpoint. Every simple path of actual degree-five vertices '
            'supplies such a peeling at arbitrary length. The complete exterior is '
            'joined by physical Kempe histories; restriction can use several exterior '
            'components. No favourable-colouring premise or endpoint repair is assumed.',
        native_controls=[control(source, degree) for degree in (7, 8)],
        original_complete_assembly_preserved=dict(coverage_entries=633,
            original_certificates=529, rules=32, matched_distinct_artifact_pairs=len(preserved)),
        new_original_certificate_removals=0, new_oracles=0, new_colouring_tables=False,
        kernel_seconds_saved_credited=0,
        remaining='An independently supplied finishing law at the resulting higher-fan '
            'contraction, native smaller-map admission and strict actual descent, and '
            'compact universal coverage. The current complete assembly retains its bases.')
    text = json.dumps(result, indent=2)+'\n'
    if args.output:
        args.output.write_text(text)
    print(text, end='')


if __name__ == '__main__':
    main()
