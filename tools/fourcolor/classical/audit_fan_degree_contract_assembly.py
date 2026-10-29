#!/usr/bin/env python3
"""Audit native fan degree descent and its exact complete-proof dependencies.

The independent replay checks the displayed boundary-triangle operations,
ordered rings and selected edges. Lean proves the universal repair transport,
valid native contractions and complete assembly. Original reference repair
certificates remain explicit inputs, and the original coverage tree remains.
"""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import json
import re

from bounded_fan_geometry import geometry
from replay_constructor_oracles import PINS

if not __debug__:
    raise SystemExit('Run without optimization: assertions validate the audit.')

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
DIRECTORY = REPO/'lean/fourcolor-classical/MettapediaFourColor'
LIBRARY = DIRECTORY.parent/'.lake/build/lib/lean/MettapediaFourColor'
REVISION = '3db71e0a786a1f19be04c5266fe3d06fed216885'
MODULES = ['FanDegreeContractInputs', 'FanDegreeContractRepair',
           'FanDegreeContractAudit', 'FanDegreeCatalogueResidual',
           'FanDegreeCatalogueSound', 'FanDegreeComplete', 'FanDegreeCompleteAudit']
PAIRS = [(7,24,26), (8,324,327), (9,567,570), (10,622,623)]
REMOVED = ['FourColor.Bulk.Cfg323.reducible', 'FourColor.Bulk.Cfg566.reducible',
           'FourColor.Bulk.Cfg621.reducible']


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


def cycle_equal(left, right):
    return len(left) == len(right) and any(
        left[i:]+left[:i] == right for i in range(len(left)))


def geometry_controls():
    inputs = (DIRECTORY/'FanDegreeContractInputs.lean').read_text()
    repairs = (DIRECTORY/'FanDegreeContractRepair.lean').read_text()
    result = []
    for degree, lower, upper in PAIRS:
        lo, hi = f'{lower:03}', f'{upper:03}'
        small, large = geometry(degree), geometry(degree,1)
        pattern = rf'def insertion{lo}_{hi} : \(subdivide graph{lo} (\d+) (\d+) (\d+)\)'
        match = re.search(pattern, repairs)
        assert match, (lo,hi)
        a,b,op = map(int,match.groups())
        fresh = len(small['adjacency'])
        assert op == small['petals'][-2]
        assert a in small['ring'] and b in small['ring']
        assert any(set(face) == {a,b,op} for face in small['faces'][:-1])
        rotation = f'def relabel{lo}_{hi} :'
        block = repairs.split(rotation,1)[1].split('def insertion',1)[0]
        labels = re.search(r'toFun := ConfigurationTable.lookup "([A-Z]+)"',block)[1]
        image = [ord(c)-ord('A') for c in labels]
        assert sorted(image) == list(range(fresh+1))
        modified = {v:set(ns) for v,ns in small['adjacency'].items()}
        modified[a].remove(b)
        modified[b].remove(a)
        modified[fresh] = {a,b,op}
        for v in (a,b,op):
            modified[v].add(fresh)
        assert {image[v]:{image[w] for w in ns} for v,ns in modified.items()} == large['adjacency']
        def boundary(label):
            text = re.search(rf'def boundary{label} : List \(Fin \d+\) := \[([^\]]+)\]',inputs)[1]
            return list(reversed([int(s.strip()) for s in text.split(',')]))
        before,after = boundary(lo),boundary(hi)
        assert set(before) == set(small['ring']) and set(after) == set(large['ring'])
        i = before.index(a)
        ordered = before[i:]+before[:i]
        assert ordered[1] == b
        extended = [image[v] for v in [a,fresh,b]+ordered[2:]]
        assert cycle_equal(list(reversed(extended)),after)
        def mark(label):
            match = re.search(
                rf'def marked{label} .*? := \(x=(\d+) ∧ y=(\d+)\)',repairs)
            assert match, label
            return {int(match[1]),int(match[2])}
        selected = mark(lo)
        assert selected == {small['hub'],small['petals'][-3]}
        assert selected != {a,b} and {image[v] for v in selected} == mark(hi)
        assert [len(small['adjacency'][v]) for v in small['core']] == [degree]+[5]*(degree-3)
        assert [len(large['adjacency'][v]) for v in large['core']] == (
            [degree]+[5]*(degree-5)+[6,5])
        result.append(dict(hub_degree=degree,lower_slot=lower,retained_upper_slot=upper,
            lower_vertices=fresh,upper_vertices=fresh+1,
            actual_boundary_triangle=[a,b,op],deleted_boundary_edge=[a,b],
            selected_old_edge=sorted(selected),exact_full_graph_isomorphism=True,
            reflected_ordered_boundary=True,same_selected_old_edge=True))
    return result


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--kernel-report',type=Path,required=True)
    parser.add_argument('--oracle-report',type=Path,
                        default=HERE/'fan-degree-contract-oracle-measurements.json')
    parser.add_argument('--output',type=Path)
    args = parser.parse_args()
    report = json.loads(args.kernel_report.read_text())
    assert report['completed'] and not report['native_code_generation']
    assert report['reference_revision'] == REVISION
    assert [row['module'] for row in report['modules']] == ['MettapediaFourColor.'+m for m in MODULES]
    assert all(row['exit_code'] == 0 for row in report['modules'])
    artifacts(report['modules'])
    for name in MODULES:
        log = (args.kernel_report.parent/(name+'.log')).read_text()
        assert 'error:' not in log and 'warning:' not in log, name
    preserved = {}
    for filename,key in [('native-fan7-assembly-measurements.json','modules'),
                         ('skeleton-degree-assembly-measurements.json','modules'),
                         ('winn-native-fan-model-measurements.json','kernel'),
                         ('fan-tail-reset-measurements.json','modules'),
                         ('fan-inner-hat-measurements.json','modules')]:
        data = json.loads((HERE/filename).read_text())
        preserved[filename] = artifacts(data[key])
    log = (args.kernel_report.parent/'FanDegreeContractAudit.log').read_text()
    match = re.search(r'Fan degree contract: 4 structural roots, 4 repair roots;\s*'
                      r'(\d+) declarations; 4 retained original bases',log)
    assert match and len([line for line in log.splitlines() if line.startswith('Audited ')]) == 8
    log = (args.kernel_report.parent/'FanDegreeCompleteAudit.log').read_text()
    marker = 'FAN_DEGREE_COMPLETE_AUDIT '
    endpoints = [json.loads(line.split(marker,1)[1]) for line in log.splitlines() if marker in line]
    assert len(endpoints) == 4 and {r['root'] for r in endpoints} == {
        'FourColor.FanDegreeComplete.'+name for name in ['fourColorTheorem',
            'colorable_of_planeDrawing','supported_source_construction','supported_source_sweep']}
    for row in endpoints:
        assert row['baseline_original_certificates'] == 532
        assert row['retained_original_certificates'] == 529
        assert row['removed_original_roots'] == REMOVED and row['new_original_roots'] == []
    oracle = json.loads(args.oracle_report.read_text())
    assert oracle['source_pins'] == PINS
    assert oracle['script_sha256'] == digest(HERE/'measure_fan_degree_contract_oracle.py')
    assert oracle['sole_match_certificates_fully_discharged'] == [24,324,567,622]
    assert oracle['sole_inputs'] == oracle['sole_inputs_closed'] == {
        '24':1677,'324':2,'567':2,'622':2}
    assert oracle['newly_discharged_slots_relative_to_native_fan7'] == [324,567,622]
    assert oracle['totals']['baseline_visits'] == 190147 and oracle['all_core_degrees_fixed']
    assert [r['hub'] for r in oracle['replays']] == list(range(7,12))
    assert all(r['exit_code'] == 0 and r['verified_marker'] for r in oracle['replays'])
    assert not oracle['oracles_disabled_control']['verified_marker']
    ledger_path = HERE/'compression-ledger.json'
    ledger = json.loads(ledger_path.read_text())
    credited,assembly = ledger['credited_compression'],ledger['complete_assembly']
    assert credited['independent_original_configuration_certificates_retained'] == 529
    assert credited['configuration_certificate_dependencies_replaced_total'] == 104
    assert credited['configuration_certificate_dependencies_replaced_by_degree_descent'] == 98
    assert assembly['reference_configuration_certificate_dependencies'] == 529
    assert assembly['consumers']['graph'] == 'FourColor.FanDegreeComplete.colorable_of_planeDrawing'
    assert ledger['bounded_fan_degree_descent']['newly_removed_original_slots'] == [324,567,622]
    result = dict(status='BOUNDED_FAN_DEGREE_COMPLETE_ASSEMBLY_AUDITED',completed=True,
        reference_revision=REVISION,native_code_generation=False,modules=report['modules'],
        audit_script_sha256=digest(Path(__file__)),ledger_sha256=digest(ledger_path),
        audit=dict(structural_roots=4,repair_roots=4,declarations=int(match[1]),
                   retained_original_base_slots=[26,327,570,623],
                   allowed_axioms=['propext','Classical.choice','Quot.sound']),
        independent_native_geometry=geometry_controls(),complete_endpoint_audits=endpoints,
        preserved_artifacts=preserved,preserved_artifact_pairs=sum(preserved.values()),
        baseline_original_certificates=532,retained_original_certificates=529,
        additional_original_certificate_removals=3,removed_original_roots=REMOVED,
        new_original_roots=[],original_certificates_removed_since_628=99,
        coverage_entries=633,published_rules=32,new_colouring_tables=False,
        new_repair_schemes=0,shared_repair='BoundaryTriangleContractRepair.descent',
        oracle_receipt_sha256=digest(args.oracle_report),
        theorem_scope='Four exact native fan pairs use the existing boundary-triangle '
            'contraction-repair law, preserving the selected interior edge, one whole '
            'assignment and ordered joint boundary. Their one-six reference bases '
            'remain explicit. R024 already has an independent native proof; the new '
            'complete endpoint removes R324, R567 and R622 and preserves that proof.',
        replay_scope='Fresh seven-leaf replay against pinned prepared reference artifacts; '
            'the original 633 certificates are not rebuilt from source here. Every earlier '
            'skeleton, native fan, model, tail and inner-hat artifact is hash-preserved.',
        kernel_seconds_saved_credited=0,certificate_bytes_saved_credited=0,
        remaining='No independent certificate-free higher-fan source strategy, arbitrary '
            'degree monotonicity, degree-eleven one-six repair or compact universal '
            'coverage is established. The original coverage entries and rules remain.')
    text = json.dumps(result,indent=2)+'\n'
    if args.output:
        args.output.write_text(text)
    print(text,end='')


if __name__ == '__main__':
    main()
