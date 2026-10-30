#!/usr/bin/env python3
"""Audit native repair chains and their complete-proof dependency difference.

The Python check independently reconstructs the displayed graph operations
from the pinned RSST data. Lean checks the native maps, selected contracts,
joint witness transport and the complete occurrence consumer.
"""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import json
import re

from configuration_map_isomorphism import records, EXPECTED_HASHES

if not __debug__:
    raise SystemExit('Run without optimization: assertions validate the audit.')

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
DIRECTORY = REPO/'lean/fourcolor-classical/MettapediaFourColor'
LIBRARY = DIRECTORY.parent/'.lake/build/lib/lean/MettapediaFourColor'
REVISION = '3db71e0a786a1f19be04c5266fe3d06fed216885'
MODULES = ['BoundaryTriangleExtensionInputs', 'BoundaryTriangleExtensionRepair',
           'BoundaryTriangleExtensionAudit', 'BoundaryTriangleExtensionResidual',
           'BoundaryTriangleExtensionSound', 'BoundaryTriangleExtensionComplete',
           'BoundaryTriangleExtensionCompleteAudit']
PAIRS = [(11,15), (27,35), (327,334), (570,576), (623,626),
         (324,327), (567,570), (622,623)]
REMOVED = [f'FourColor.Bulk.Cfg{n-1:03}.reducible' for n in [11,27,327,570,623]]


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def artifacts(rows):
    for row in rows:
        name = row['module'].split('.')[-1]
        assert digest(DIRECTORY/(name+'.lean')) == row['source_sha256'], name
        obj = LIBRARY/(name+'.olean')
        assert digest(obj) == row['olean_sha256'], name
        assert obj.stat().st_size == row['olean_bytes'], name
    return len(rows)


def cyclic(left, right):
    return len(left) == len(right) and any(
        left[i:]+left[:i] == right for i in range(len(left)))


def geometry_controls(source):
    assert digest(source) == EXPECTED_HASHES['configurations']
    catalogue = records(source.read_text())
    inputs = (DIRECTORY/'BoundaryTriangleExtensionInputs.lean').read_text()
    repair = (DIRECTORY/'BoundaryTriangleExtensionRepair.lean').read_text()

    def adjacency(slot):
        row = catalogue[slot-1]
        return {v: {b-1 for a,b in row['darts'] if a-1 == v}
                for v in range(row['vertices'])}

    def ring(slot):
        match = re.search(rf'def boundary{slot:03} : List \(Fin \d+\) := \[([^\]]+)\]', inputs)
        assert match, slot
        result = list(reversed([int(s.strip()) for s in match[1].split(',')]))
        assert set(result) == set(range(catalogue[slot-1]['ring']))
        assert cyclic(result, sorted(result)) or cyclic(result[::-1], sorted(result))
        return result

    def marks(slot):
        block = repair.split(f'def marked{slot:03} ',1)[1].split('instance',1)[0]
        return {frozenset((int(a),int(b))) for a,b in re.findall(
            r'x = (\d+) ∧ y = (\d+)', block)}

    result = []
    for lower,upper in PAIRS:
        label = f'{lower:03}_{upper:03}'
        small,large = adjacency(lower),adjacency(upper)
        block = repair.split(f'def vertices{label} ',1)[1].split('def insertion',1)[0]
        fresh = int(re.search(r'\| none => (\d+)',block)[1])
        encoded = re.search(r'\| some i => ConfigurationTable.lookup ("[^"]+") i',block)[1]
        image = [ord(c)-65 for c in json.loads(encoded)] + [fresh]
        assert sorted(image) == list(range(len(large)))
        match = re.search(rf'def insertion{label} : \(subdivide graph{lower:03} '
                          r'(\d+) (\d+) (\d+)\)',repair)
        assert match, label
        a,b,c = map(int,match.groups())
        assert b in small[a] and c in small[a] and c in small[b]
        before,after = ring(lower),ring(upper)
        i = before.index(a)
        before = before[i:]+before[:i]
        assert before[1] == b and c not in before
        modified = {v:set(ns) for v,ns in small.items()}
        z = len(small)
        modified[a].remove(b)
        modified[b].remove(a)
        modified[z] = {a,b,c}
        for v in (a,b,c):
            modified[v].add(z)
        assert {image[v]:{image[w] for w in ns} for v,ns in modified.items()} == large
        extended = [image[v] for v in [a,z]+before[1:]]
        forward,reflected = cyclic(extended,after),cyclic(extended[::-1],after)
        assert forward or reflected
        assert frozenset((a,b)) not in marks(lower)
        assert {frozenset(image[v] for v in edge) for edge in marks(lower)} == marks(upper)
        assert all(fresh not in edge for edge in marks(upper))
        result.append(dict(lower=lower,upper=upper,
            lower_vertices=len(small),upper_vertices=len(large),
            boundary_triangle=[a,b,c],selected_edge_count=len(marks(lower)),
            full_graph_isomorphism=True,ordered_boundary_reflected=reflected,
            all_selected_edges_retained=True))
    return result


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--kernel-reports',type=Path,nargs='+',required=True)
    parser.add_argument('--configurations',type=Path,required=True)
    parser.add_argument('--output',type=Path)
    args = parser.parse_args()
    latest,logs,failed_attempts = {},{},[]
    for path in args.kernel_reports:
        report = json.loads(path.read_text())
        assert not report['native_code_generation']
        assert report['reference_revision'] == REVISION
        for row in report['modules']:
            name = row['module'].split('.')[-1]
            if row['exit_code'] != 0:
                failed_attempts.append(row)
                continue
            latest[name] = row
            log = (path.parent/(name+'.log')).read_text()
            logs[name] = log
    assert set(latest) == set(MODULES)
    modules = [latest[name] for name in MODULES]
    for name in MODULES:
        assert 'error:' not in logs[name] and 'warning:' not in logs[name], name
    artifacts(modules)
    old = json.loads((HERE/'fan-degree-contract-assembly-measurements.json').read_text())
    preserved = artifacts(old['modules'])
    audit = logs['BoundaryTriangleExtensionAudit']
    match = re.search(r'Boundary triangle extension: 8 structural roots, 8 repair roots;\s*'
                      r'(\d+) declarations; 5 retained original bases',audit)
    assert match and len([s for s in audit.splitlines() if s.startswith('Audited ')]) == 16
    marker = 'BOUNDARY_TRIANGLE_EXTENSION_COMPLETE_AUDIT '
    endpoints = [json.loads(line.split(marker,1)[1])
                 for line in logs['BoundaryTriangleExtensionCompleteAudit'].splitlines()
                 if marker in line]
    assert len(endpoints) == 4
    assert {r['root'] for r in endpoints} == {
        'FourColor.BoundaryTriangleExtensionComplete.'+n for n in
        ['fourColorTheorem','colorable_of_planeDrawing',
         'supported_source_construction','supported_source_sweep']}
    for row in endpoints:
        assert row['baseline_original_certificates'] == 529
        assert row['retained_original_certificates'] == 524
        assert row['removed_original_roots'] == REMOVED and row['new_original_roots'] == []
    result = dict(status='BOUNDARY_TRIANGLE_EXTENSION_COMPLETE_ASSEMBLY_AUDITED',completed=True,
        reference_revision=REVISION,native_code_generation=False,modules=modules,
        superseded_failed_attempts=failed_attempts,
        audit_script_sha256=digest(Path(__file__)),
        reference_configurations_sha256=digest(args.configurations),
        audit=dict(structural_roots=8,repair_roots=8,declarations=int(match[1]),
                   retained_original_base_slots=[15,35,334,576,626],
                   allowed_axioms=['propext','Classical.choice','Quot.sound']),
        independent_native_geometry=geometry_controls(args.configurations),
        complete_endpoint_audits=endpoints,preserved_baseline_artifact_pairs=preserved,
        baseline_original_certificates=529,retained_original_certificates=524,
        additional_original_certificate_removals=5,removed_original_roots=REMOVED,
        new_original_roots=[],original_certificates_removed_since_628=104,
        coverage_entries=633,published_rules=32,new_colouring_tables=False,
        new_repair_schemes=0,shared_repair='BoundaryTriangleContractRepair.descent',
        kernel_seconds_saved_credited=0,certificate_bytes_saved_credited=0,
        theorem_scope='Eight native repairs share five retained bases. The three two-step '
            'fan chains transport one compatible selected contract through both operations. '
            'Every complete endpoint removes exactly five additional original repair roots.',
        replay_scope='Fresh seven-leaf replay against pinned prepared reference artifacts; '
            'the original catalogue is not rebuilt. Baseline source/object hashes are preserved.',
        remaining='The further candidate domain, independent higher-fan selection and '
            'compact universal coverage are separate obligations. No coverage entry or rule is removed.')
    text = json.dumps(result,indent=2)+'\n'
    if args.output:
        args.output.write_text(text)
    print(text,end='')


if __name__ == '__main__':
    main()
