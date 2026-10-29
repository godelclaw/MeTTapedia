#!/usr/bin/env python3
"""Audit joint cap projection, conserved matching choices and native controls.

The universal interpretation and conservation laws are Lean proofs. This
independent replay checks their displayed graph/word controls and records
the separately program-checked terminal factorization. It admits no new
configuration oracle or certificate removal.
"""
from argparse import ArgumentParser
from hashlib import sha256
from itertools import product
from functools import reduce
from operator import xor
from pathlib import Path
import json
import re

from audit_joint_component_update import rotation, component
from audit_winn_end_mixed_repair import literal
from bounded_fan_geometry import geometry, extend
from probe_diamond_kempe import matches
from probe_fan_terminal_factorization import triangle

if not __debug__:
    raise SystemExit('Run without optimization: assertions validate the audit.')

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
SOURCE = REPO/'lean/fourcolor-classical/MettapediaFourColor'
LIBRARY = SOURCE.parent/'.lake/build/lib/lean'
MODULES = ['KempeConservedBlock','KempeConservedFiber','FanCapProjection','FanCapProjectionNative',
    'FanConservedCapConsumers','FanCapProjectionAudit']


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def part(source, degree):
    return source.split('namespace Degree'+str(degree), 1)[1].split(
        'end Degree'+str(degree), 1)[0]


def trace(values):
    return tuple(a^b for a,b in zip(values, values[1:]+values[:1]))


def native_control(native, original, consumers, degree):
    block = part(native, degree)
    stars = literal(part(original, degree), 'stars')
    values = literal(block, 'values')
    at = [int(x) for x in re.search(r'atVertex := !\[([^]]+)\]', block)[1].split(',')]
    far = int(re.search(r'far := (\d+)', block)[1])
    middle = literal(block, 'middle')
    fan = geometry(degree, 1)
    hub, hole = fan['hub'], fan['petals'][-3]
    marked = frozenset((hub, hole))
    assert len(stars) == len(values) == len(fan['adjacency'])+2
    assert all((values[i] == values[j]) == (frozenset((i,j)) == marked)
        for i, ns in enumerate(stars) for j in ns)
    assert all(fan['adjacency'][i] <= set(ns) for i, ns in enumerate(stars)
        if i in fan['adjacency'])
    assert all(set(stars[i]) == ns for i, ns in fan['adjacency'].items()
        if i in fan['core'])
    assert values[at[2]] == values[far]
    cap = triangle()
    endpoint = lambda i,j: far if i == 2 and j in (3,7) else at[i]
    assert all(endpoint(j,i) in stars[endpoint(i,j)] and
        frozenset((endpoint(i,j),endpoint(j,i))) != marked
        for i,ns in cap['adjacency'].items() for j in ns)
    projected = [values[i] for i in at]
    assert all(projected[i] != projected[j]
        for i,ns in cap['adjacency'].items() for j in ns)
    boundary = [at[0],at[1],at[2],*middle,far,at[3],at[4],at[5]]
    assert boundary == fan['ring']
    word = trace([values[i] for i in boundary])
    cap_word = word[:2]+word[-4:]
    assert cap_word == trace(projected[:6])
    tested = 0
    for colours in product(range(4), repeat=len(fan['core'])):
        whole = dict(zip(fan['ring'], (values[i] for i in fan['ring'])))
        whole.update(zip(fan['core'], colours))
        assert not all(whole[i] != whole[j]
            for i,ns in fan['adjacency'].items() for j in ns)
        tested += 1

    matching = part(consumers, degree)
    symbols = re.search(r'def gram : Chromogram :=\s*\[([^]]+)\]', matching)[1]
    gram = ''.join({'.push':'[','.pop0':'0','.pop1':'1','.skip':'s'}[s.strip()]
        for s in symbols.split(','))
    answers = matches(gram)
    mid_indices = set(range(2,len(word)-4))
    assert word in answers
    assert all(reduce(xor, (w[i] for i in mid_indices), 0) == 0 for w in answers)
    swapped = tuple(5-c if i in mid_indices and c in (2,3) else c
        for i,c in enumerate(word))
    assert swapped in answers and swapped != word
    assert swapped[:2]+swapped[-4:] == cap_word
    return dict(hub_degree=degree, native=rotation(stars),
        source_assignment=values, marked_edge=[hub,hole],
        ordered_full_boundary=boundary, ordered_cap_vertices=at[:6],
        near=at[2], far=far, middle_vertices=middle,
        projected_complete_cap_colouring=projected,
        fixed_boundary_core_assignments_rejected=tested,
        matching_control=dict(chromogram=gram, matching_answers=len(answers),
            original_trace=list(word), changed_trace=list(swapped),
            all_response_middle_sums_zero=True, full_cap_retained=True,
            physical_exterior_matching_claimed=False),
        scope='Ordinary spherical native occurrences, not minimal-counterexample '
            'hosts or trapped physical Kempe classes.')


def paired_fold_control():
    path = HERE/'fan-paired-fold-obstruction.json'
    data = json.loads(path.read_text())
    target, smaller = data['target'], data['smaller']
    assert rotation(target['stars']) == target['geometry']
    assert rotation(smaller['stars']) == smaller['geometry']
    assert smaller['geometry']['darts'] < target['geometry']['darts']
    colours = smaller['whole_colouring']
    assert all(colours[v] != colours[w]
        for v,ns in enumerate(smaller['stars']) for w in ns)
    exterior = data['outside']
    vertices = exterior['vertices']
    edges = {int(v):set(ns) for v,ns in exterior['adjacency'].items()}
    before, after = dict(zip(vertices,exterior['first'])), dict(zip(vertices,exterior['second']))
    embed = smaller['vertex_embedding_into_target']
    assert len(embed) == len(set(embed)) == 14
    assert set(embed) == set(range(16))-{3,11}
    source_edges = {tuple(sorted((embed[v],embed[w])))
        for v,ns in enumerate(smaller['stars']) for w in ns}
    retained_edges = {tuple(sorted((v,w)))
        for v,ns in enumerate(target['stars']) for w in ns if v in embed and w in embed}
    assert source_edges-retained_edges == {(2,12)}
    assert not retained_edges-source_edges
    assert all(colours[i] == before[embed[i]] for i in range(9))
    active = component(edges,before,(0,1),3,set(vertices))
    assert active == {3} == set(exterior['actual_component'])
    assert all(after[v] == (1-before[v] if v in active else before[v]) for v in vertices)
    whole = dict(adjacency={i:set(ns) for i,ns in enumerate(target['stars'])})
    for field in (before,after):
        assert all(field[v] != field[w] for v in vertices for w in edges[v])
        assert extend(whole,field) is None
    current = before.copy()
    for move in data['alternative_history']:
        pair = tuple(move['pair'])
        selected = component(edges,current,pair,move['component'][0],set(vertices))
        assert selected == set(move['component'])
        current = {v:(pair[1] if current[v] == pair[0] else pair[0])
            if v in selected else current[v] for v in vertices}
        assert all(current[v] != current[w] for v in vertices for w in edges[v])
    final = data['final_whole_target']
    assert all(final[v] == current[v] for v in vertices)
    assert all(final[v] != final[w] for v,ns in enumerate(target['stars']) for w in ns)
    return dict(status='PROGRAM_PHYSICAL_COUNTEREXAMPLE_TO_PRESCRIBED_PAIR_FOLD',
        fixture_sha256=digest(path), smaller_vertices=14, target_vertices=16,
        source_darts=72, target_darts=84, proper_smaller_whole_field=True,
        deleted_target_vertices=[3,11], inserted_source_edge=[2,12],
        prescribed_actual_exterior_component=[3], both_immediate_choices_fail=True,
        alternative_actual_history=data['alternative_history'],
        final_whole_target_proper=True, scope=data['scope'], lean_proved=False)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--kernel-report', type=Path, required=True)
    parser.add_argument('--terminal-report', type=Path, required=True)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    report = json.loads(args.kernel_report.read_text())
    assert report['completed'] and not report['native_code_generation']
    assert report['reference_revision'] == '3db71e0a786a1f19be04c5266fe3d06fed216885'
    assert [r['module'] for r in report['modules']] == [
        'MettapediaFourColor.'+m for m in MODULES]

    def artifacts(rows):
        names = set()
        for row in rows:
            name = row['module'].split('.')[-1]
            assert row.get('exit_code',0) == 0
            assert digest(SOURCE/(name+'.lean')) == row['source_sha256'], name
            assert digest(LIBRARY/'MettapediaFourColor'/(name+'.olean')) == row['olean_sha256'], name
            names.add(name)
        return names

    artifacts(report['modules'])
    for module in MODULES:
        module_log = (args.kernel_report.parent/(module+'.log')).read_text()
        assert 'warning:' not in module_log and 'error:' not in module_log, module
    preserved = set()
    for receipt in ['facial-contract-transport-measurements.json',
            'fan-degree-contract-assembly-measurements.json','native-fan7-assembly-measurements.json',
            'skeleton-degree-assembly-measurements.json','winn-native-fan-model-measurements.json',
            'fan-tail-reset-measurements.json','fan-inner-hat-measurements.json']:
        earlier = json.loads((HERE/receipt).read_text())
        preserved |= artifacts(earlier.get('modules',earlier.get('kernel',[])))
    log = (args.kernel_report.parent/'FanCapProjectionAudit.log').read_text()
    match = re.search(r'Fan cap projection: 15 structural roots, 6 consumers, 20 controls;\s*'
        r'(\d+) declarations;', log)
    assert match and 'zero original certificates or complete endpoints' in log
    assert 'warning:' not in log and 'error:' not in log
    terminal = json.loads(args.terminal_report.read_text())
    assert terminal['status'] == 'PROGRAM_TERMINAL_CAP_FACTORIZATION_ONLY'
    assert terminal['script_sha256'] == digest(HERE/'probe_fan_terminal_factorization.py')
    assert [r['terminal_bad_orbits'] for r in terminal['configurations']] == [81,284,810,2471,7371]
    assert all(r['factorization_mismatches'] == 0 and r['independent_initial_graph_support']
        and r['all_middle_games_clear'] for r in terminal['configurations'])
    native = (SOURCE/'FanCapProjectionNative.lean').read_text()
    original = (SOURCE/'FacialContractTransportNative.lean').read_text()
    consumers = (SOURCE/'FanConservedCapConsumers.lean').read_text()
    result = dict(status='LEAN_CONSERVED_BLOCK_AND_NATIVE_CAP_INTERPRETATION',
        modules=report['modules'], audit_script_sha256=digest(Path(__file__)),
        audit=dict(structural_roots=15, consumers=6, controls=20,
            declarations=int(match[1]), allowed_axioms=['propext','Classical.choice','Quot.sound'],
            original_configuration_certificates=0, completed_endpoints=0),
        native_controls=[native_control(native,original,consumers,d) for d in (7,8)],
        paired_fold_program_control=paired_fold_control(),
        terminal_factorization_program=terminal,
        theorem_scope='Any conserved colour-sum block excludes crossing chords of the same '
            'chromogram and supports a joint internal permutation. Its middle fibre is '
            'Kempe-closed with the same complete cap and palette phase retained; every '
            'matching response lifts. Any native source interpreted '
            'by the exact cap seed projects to one proper triangle555 colouring when its '
            'middle gap vanishes. Ordered cap observations and complete witnesses are retained.',
        original_complete_assembly_preserved=dict(coverage_entries=633,
            retained_original_certificates=529, discharging_rules=32,
            matched_earlier_artifact_pairs=len(preserved)),
        new_oracles=0, additional_original_certificates_removed=0,
        no_colouring_tables=True, kernel_seconds_saved_credited=0,
        remaining='Uniform fan terminal-kernel containment, in particular forcing a '
            'persistent obstruction to conserve the zero middle gap; universal higher-fan '
            'finishing and its native strict reduction. Finite program identities do not '
            'supply this theorem. The complete assembly retains its current bases.')
    text = json.dumps(result,indent=2)+'\n'
    if args.output:
        args.output.write_text(text)
    print(text,end='')


if __name__ == '__main__':
    main()
