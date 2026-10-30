#!/usr/bin/env python3
"""Audit compatible native repair chains and complete endpoint dependencies.

Geometry is independently checked against the pinned RSST configurations.
Lean supplies actual-map repair, valid contraction, common-exterior witness
transport and strict descent through the unchanged occurrence consumer.
"""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import json
import re

from configuration_map_isomorphism import records, EXPECTED_HASHES
from audit_boundary_triangle_extensions import artifacts, cyclic, REVISION

if not __debug__:
    raise SystemExit('Run without optimization: assertions validate the audit.')

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
DIRECTORY = REPO/'lean/fourcolor-classical/MettapediaFourColor'
SPEC = HERE/'triangle-chain-spec.json'


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def geometry(source, batches):
    assert digest(source) == EXPECTED_HASHES['configurations']
    catalogue = records(source.read_text())
    checked = []
    for batch in batches:
        prefix = batch['prefix']
        inputs = (DIRECTORY/(prefix+'Inputs.lean')).read_text()
        repair = (DIRECTORY/(prefix+'Repair.lean')).read_text()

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

        for step in batch['steps']:
            lower,upper = step['lower'],step['upper']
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
            for slot,key in [(lower,'child_contract'),(upper,'parent_contract')]:
                assert marks(slot) == {frozenset((a-1,b-1)) for a,b in step[key]}
            checked.append(dict(lower=lower,upper=upper,batch=prefix,
                lower_vertices=len(small),upper_vertices=len(large),
                boundary_triangle=[a,b,c],selected_edge_count=len(marks(lower)),
                full_graph_isomorphism=True,ordered_boundary_reflected=reflected,
                all_selected_edges_retained=True))
    return checked


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--kernel-reports',type=Path,nargs='+',required=True)
    parser.add_argument('--configurations',type=Path,required=True)
    parser.add_argument('--output',type=Path)
    args = parser.parse_args()
    spec = json.loads(SPEC.read_text())
    batches = spec['batches']
    slots = sorted(n for b in batches for n in b['slots'])
    assert len(slots) == len(set(slots)) == 51
    assert set(spec['candidate_slots']) == set(slots+spec['pilot_slots']+[360])
    assert len(spec['candidate_slots']) == 57
    expected = [b['prefix']+suffix for b in batches for suffix in ['Inputs','Repair','Audit']]
    expected += ['TriangleChainResidual','TriangleChainSound','TriangleChainComplete',
        'TriangleChainCompleteAudit','TriangleChainResidualInputs',
        'TriangleChainContractObstruction','TriangleChainContractObstructionAudit']
    latest,logs = {},{}
    for path in args.kernel_reports:
        report = json.loads(path.read_text())
        assert not report['native_code_generation']
        assert report['reference_revision'] == REVISION
        assert report['completed'],path.name
        for row in report['modules']:
            assert row['exit_code'] == 0
            name = row['module'].split('.')[-1]
            latest[name] = row
            logs[name] = (path.parent/(name+'.log')).read_text()
    assert set(latest) == set(expected),(set(latest)-set(expected),set(expected)-set(latest))
    modules = [latest[name] for name in expected]
    for name in expected:
        assert 'error:' not in logs[name] and 'warning:' not in logs[name],name
    artifacts(modules)
    old = json.loads((HERE/'boundary-triangle-extension-measurements.json').read_text())
    preserved = artifacts(old['modules'])
    geometry_rows = geometry(args.configurations,batches)
    assert len(geometry_rows) == 51
    audit_rows = []
    for b in batches:
        name = b['prefix']
        text = logs[name+'Audit']
        hit = re.search(rf'{name}: (\d+) structural roots, (\d+) repair roots;\s*'
                        r'(\d+) declarations; (\d+) retained original bases',text)
        assert hit,name
        ns,nr,nd,nb = map(int,hit.groups())
        assert ns == nr == len(b['slots']) and nb == len(b['bases'])
        assert len([s for s in text.splitlines() if s.startswith('Audited ')]) == ns+nr
        audit_rows.append(dict(prefix=name,structural_roots=ns,repair_roots=nr,
            audited_declarations=nd,retained_bases=b['bases']))
    hit = re.search(r'Inherited contract obstruction: 13 roots;\s*'
                    r'(\d+) declarations; no original repair certificates; standard axioms.',
                    logs['TriangleChainContractObstructionAudit'])
    assert hit
    marker = 'TRIANGLE_CHAIN_COMPLETE_AUDIT '
    endpoints = [json.loads(line.split(marker,1)[1]) for line in
        logs['TriangleChainCompleteAudit'].splitlines() if marker in line]
    assert len(endpoints) == 4
    assert {r['root'] for r in endpoints} == {'FourColor.TriangleChainComplete.'+n for n in
        ['fourColorTheorem','colorable_of_planeDrawing','supported_source_construction',
         'supported_source_sweep']}
    removed = endpoints[0]['removed_original_roots']
    assert sorted(int(re.search(r'(?:Cfg|Hyb)(\d+)',r)[1])+1 for r in removed) == slots
    for row in endpoints:
        assert row['baseline_original_certificates'] == 524
        assert row['retained_original_certificates'] == 473
        assert row['removed_original_roots'] == removed and row['new_original_roots'] == []
    result = dict(status='COMPATIBLE_TRIANGLE_CHAINS_COMPLETE_ASSEMBLY_AUDITED',completed=True,
        reference_revision=REVISION,native_code_generation=False,modules=modules,
        audit_script_sha256=digest(Path(__file__)),spec_sha256=digest(SPEC),
        generator_sha256=digest(HERE/'generate_boundary_triangle_extensions.py'),
        reference_configurations_sha256=digest(args.configurations),
        branch_audits=audit_rows,independent_native_geometry=geometry_rows,
        complete_endpoint_audits=endpoints,preserved_pilot_artifact_pairs=preserved,
        allowed_axioms=['propext','Classical.choice','Quot.sound'],
        baseline_original_certificates=524,retained_original_certificates=473,
        additional_original_certificate_removals=51,
        goal_baseline_original_certificates=529,removals_from_goal_baseline=56,
        original_certificates_removed_since_628=155,removed_original_roots=removed,
        new_original_roots=[],coverage_entries=633,published_rules=32,
        new_colouring_tables=False,new_repair_schemes=0,
        shared_repair='BoundaryTriangleContractRepair.descent',
        kernel_seconds_saved_credited=0,certificate_bytes_saved_credited=0,
        classified_candidate_domain=dict(total=57,integrated=sorted(slots+spec['pilot_slots']),
            original_retained=[360],uncategorized=[],
            obstruction='R394 to R377 has a whole contracted field. The inherited R360 '
                'contract identifies both ends of the unselected edge 6--7. '
                'No native contracted source exists for this proposed second step.',
            obstruction_roots=13,obstruction_declarations=int(hit[1]),
            scope='The chosen chain fails. Other contracts or repair operations are not refuted.'),
        theorem_scope='51 native repairs compose through exact maps, valid contracts and '
            'one complete assignment. Four complete endpoints lose exactly these 51 original '
            'roots. R360 remains a classical repair; no source or coverage assumption is added.',
        replay_scope='Fresh leaf replays against pinned prepared reference artifacts. '
            'The complete dependency audit preserves every pilot source and object hash. '
            'Reference modules can still bundle unused original declarations; this is a '
            'theorem-dependency audit, not removal of every source or compiled import.',
        remaining='Independent higher-fan finishing, ambient strip repair and compact universal '
            'coverage remain open. No coverage entry or discharging rule is removed.')
    text = json.dumps(result,indent=2)+'\n'
    if args.output:
        args.output.write_text(text)
    print(text,end='')


if __name__ == '__main__':
    main()
