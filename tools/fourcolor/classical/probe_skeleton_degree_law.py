#!/usr/bin/env python3
"""Replay prescribed-degree variants of one exact embedded skeleton.

Original mathematics and research software: Robertson, Sanders, Seymour and
Thomas. Sources must be obtained separately and are not redistributed here.
Configuration and chromogram semantics follow Gonthier/Werner and Emery.
The embedded graph generator is independent of the original D/C checker.
Results are program evidence, not a universal degree-monotonicity theorem.
"""

import argparse
from collections import Counter
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import re
import subprocess
import time

import networkx as nx

from configuration_map_isomorphism import records, EXPECTED_HASHES
from audit_capped_triangle_strip import from_faces, map_iso, verify_rotations
from measure_strip_fan_leverage import serialize
from replay_capped_strip_dreducibility import SOURCE_HASH, prepare_checker

if not __debug__:
    raise SystemExit("Run without Python optimization: assertions are audit checks.")

def skeleton(row):
    r=row['ring']; n=row['vertices']-r
    stars={v-r-1:[] for v in range(r+1,row['vertices']+1)}
    for u,v in row['darts']:
        if u>r and v>r:stars[u-r-1].append(v-r-1)
    graph=nx.Graph();graph.add_nodes_from(stars)
    graph.add_edges_from((u,v) for u,ns in stars.items() for v in ns)
    faces=[];seen=set()
    for u,ns in stars.items():
        for v in ns:
            if (u,v) in seen:continue
            f=[];edge=(u,v)
            while edge not in seen:
                seen.add(edge);a,b=edge;f.append(a)
                ns=stars[b];edge=(b,ns[(ns.index(a)+1)%len(ns)])
            assert edge==(u,v)
            faces.append(f)
    outer=max(faces,key=len)
    assert len(outer)==n and len(set(outer))==n
    assert all(len(f)==3 for f in faces if f is not outer)
    return dict(stars=stars,graph=graph,faces=[f for f in faces if f is not outer],boundary=outer[::-1])

def align(row, anchor):
    if row['vertices']-row['ring']!=len(anchor['stars']):return []
    preliminary=nx.Graph();preliminary.add_nodes_from(range(len(anchor['stars'])))
    preliminary.add_edges_from((u-row['ring']-1,v-row['ring']-1) for u,v in row['darts']
        if u>row['ring'] and v>row['ring'])
    if not nx.is_isomorphic(preliminary,anchor['graph']):return []
    data=skeleton(row);out=[]
    for m in nx.algorithms.isomorphism.GraphMatcher(data['graph'],anchor['graph']).isomorphisms_iter():
        mapped=[m[v] for v in data['boundary']];want=anchor['boundary']
        if not any(all(mapped[i]==want[(shift+sign*i)%len(anchor['stars'])] for i in range(len(anchor['stars'])))
                                                    for sign in [1,-1] for shift in range(len(anchor['stars']))):continue
        degrees=[0]*len(anchor['stars'])
        for v in data['stars']:degrees[m[v]]=len([w for a,w in row['darts'] if a==v+row['ring']+1])
        out.append((degrees,m))
    return out

def complete(degrees, anchor):
    boundary=anchor['boundary'];q=len(boundary);faces=[f[:] for f in anchor['faces']]
    lengths=[degrees[v]-len(anchor['stars'][v]) for v in boundary]
    if min(lengths)<1:return None
    parent=list(range(q))
    def find(i):
        if parent[i]!=i:parent[i]=find(parent[i])
        return parent[i]
    for i,length in enumerate(lengths):
        if length==1:parent[find(i)]=find((i-1)%q)
    roots=list(dict.fromkeys(find(i) for i in range(q)));names={v:q+k for k,v in enumerate(roots)}
    outer=[names[find(i)] for i in range(q)];fresh=q+len(roots);ring=[]
    for i,v in enumerate(boundary):
        path=[outer[(i-1)%q]]
        for _ in range(max(0,lengths[i]-2)):path.append(fresh);fresh+=1
        path.append(outer[i])
        if lengths[i]==1:
            if path[0]!=path[1]:return None
        else:
            ring.extend(path[:-1]);faces.extend([[v,a,b] for a,b in zip(path,path[1:])])
        faces.append([boundary[(i+1)%q],v,outer[i]])
    if len(set(ring))!=len(ring) or len(ring)<3:return None
    faces.append(ring[::-1]);order=ring+list(range(q));labels={v:i for i,v in enumerate(order)}
    if len(labels)!=fresh:return None
    try:
        g=from_faces([[labels[v] for v in f] for f in faces],list(range(len(ring))))
        g['core']=list(range(len(ring),len(order)));verify_rotations(g)
    except (AssertionError,KeyError):return None
    assert all(len(g['adjacency'][labels[v]])==degrees[v] for v in range(q))
    g['core_labels']={v:labels[v] for v in range(q)}
    return g



def compile_checker(directory, name, source):
    (directory / (name + '.c')).write_text(source)
    subprocess.run(['gcc', '-O2', '-std=gnu89', '-w', name + '.c', '-o', name],
                   cwd=directory, check=True, capture_output=True, text=True)
    return directory / name


def run_checker(executable, path, timeout):
    result = subprocess.run([str(executable), path.name], cwd=path.parent,
                            capture_output=True, text=True, timeout=timeout)
    path.with_suffix('.out').write_text(result.stdout + result.stderr)
    return result


def contraction_driver(source):
    """Preserve D/C equations; try each single internal edge on one D kernel."""
    old = '      checkcontract(live, nlive, diffangle, sameangle, contract, power);'
    assert source.count(old) == 1
    driver = '''      (void) printf("FINAL_NLIVE %ld\\n", nlive);
      if(nlive) {
        long ca,cb,ci;
        for(ca=ring+1;ca<=graph[0][0];ca++)
          for(ci=1;ci<=graph[ca][0];ci++) {
            cb=graph[ca][ci];
            if(cb<=ca || cb<=ring) continue;
            graph[0][3]=nlive;
            graph[0][4]=1; graph[0][5]=ca; graph[0][6]=cb;
            findangles(graph, angle, diffangle, sameangle, contract);
            family_contract_ok=0;
            checkcontract(live, nlive, diffangle, sameangle, contract, power);
            (void) printf("SINGLE_CONTRACT %ld %ld %ld\\n",ca,cb,family_contract_ok);
          }
      }
'''
    source = source.replace(old, driver, 1)
    assert source.count('\nmain(argc, argv)') == 1
    source = source.replace('\nmain(argc, argv)',
                            '\nlong family_contract_ok;\n\nmain(argc, argv)', 1)
    assert source.count('exit(26);') == 1
    source = source.replace('exit(26);', 'return;', 1)
    confirmed = '(void) printf("               ***  Contract confirmed  ***\\n\\n");'
    assert source.count(confirmed) == 2
    source = source.replace(confirmed, 'family_contract_ok=1; ' + confirmed)
    extent = ('      (void) printf("\\n   *** ERROR: DISCREPANCY IN NUMBER OF '
              'EXTENDING COLOURINGS ***\\n");\n      exit(31);')
    assert source.count(extent) == 1
    return source.replace(extent,
                          '      (void) printf("\\n   Extent computed independently.\\n");', 1)


def below(low, high):
    return all(a <= b for a, b in zip(low, high))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rsst', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--receipt', type=Path)
    parser.add_argument('--anchor-slot', type=int, default=22)
    parser.add_argument('--timeout', type=float, default=300)
    args = parser.parse_args()
    source = (args.rsst / 'reduce.c').read_bytes()
    data = (args.rsst / 'unavoidable.conf').read_bytes()
    assert sha256(source).hexdigest() == SOURCE_HASH
    assert sha256(data).hexdigest() == EXPECTED_HASHES['configurations']
    catalogue = records(data.decode())
    assert 1 <= args.anchor_slot <= len(catalogue)
    anchor = skeleton(catalogue[args.anchor_slot - 1])
    size = len(anchor['stars'])
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    started = time.monotonic()
    members = []
    for slot, row in enumerate(catalogue, 1):
        variants = align(row, anchor)
        if not variants:
            continue
        degrees, mapping = min(variants, key=lambda item: item[0])
        graph = complete(degrees, anchor)
        assert graph is not None
        bridge = map_iso(graph, row)
        assert bridge is not None, (slot, degrees)
        members.append(dict(slot=slot, degrees=degrees,
                            variants=[x[0] for x in variants], ring=row['ring'],
                            contract=row['contract'], bridge=bridge))
    # Replay the selected original members with every published assertion intact.
    blocks = [x for x in re.split(r'\n\s*\n', data.decode().strip()) if x.strip()]
    assert len(blocks) == len(catalogue)
    original_input = output / 'original-members.conf'
    original_input.write_text('\n\n'.join(blocks[x['slot'] - 1] for x in members) + '\n\n')
    marker = '      checkcontract(live, nlive, diffangle, sameangle, contract, power);'
    assert source.decode().count(marker) == 1
    controls = compile_checker(output, 'reduce_controls', source.decode().replace(
        marker, '      (void) printf("FINAL_NLIVE %ld\\n", nlive);\n' + marker, 1))
    result = run_checker(controls, original_input, args.timeout)
    result.check_returncode()
    parsed = list(re.finditer(r'This has ring-size (\d+).*?FINAL_NLIVE (\d+)',
                              result.stdout, re.S))
    assert len(parsed) == len(members)
    for member, match in zip(members, parsed):
        assert int(match[1]) == member['ring']
        member['D_kernel'] = int(match[2])
        member['extent'] = int(re.search(r'There are (\d+) colourings that extend',
                                         match.group())[1])
    c_count = sum(bool(m['D_kernel']) for m in members)
    assert result.stdout.count('Contract confirmed') == c_count
    ranges = [sorted({v[i] for m in members for v in m['variants']}) for i in range(size)]
    rows, generated = [], []
    for vector in product(*ranges):
        graph = complete(vector, anchor)
        if graph is None:
            rows.append(dict(degrees=vector, admitted=False))
            continue
        ring = len(graph['ring'])
        row = dict(degrees=vector, admitted=True, ring=ring, tested=ring <= 14)
        if row['tested']:
            row['index'] = len(generated)
            generated.append(serialize('degree_' + '_'.join(map(str, vector)), graph))
        rows.append(row)
    box_input = output / 'degree-box.conf'
    box_input.write_text('\n'.join(generated) + '\n\n')
    engine = compile_checker(output, 'reduce_single_contract', contraction_driver(source.decode()))
    result = run_checker(engine, box_input, args.timeout)
    result.check_returncode()
    parts = re.split(r'   This has ring-size ', result.stdout)[1:]
    tested = [row for row in rows if row.get('tested')]
    assert len(parts) == len(tested)
    edge_count = sum(map(len, anchor['stars'].values())) // 2
    for row, part in zip(tested, parts):
        assert int(part.split(',')[0]) == row['ring']
        row['D_kernel'] = int(re.search(r'FINAL_NLIVE (\d+)', part)[1])
        row['extent'] = int(re.search(r'There are (\d+) colourings that extend', part)[1])
        attempts = re.findall(r'SINGLE_CONTRACT (\d+) (\d+) (\d+)', part)
        assert len(attempts) == (edge_count if row['D_kernel'] else 0)
        row['single_internal_contracts'] = [
            [int(a) - row['ring'] - 1, int(b) - row['ring'] - 1]
            for a, b, good in attempts if good == '1']
    lookup = {tuple(row['degrees']): row for row in tested}
    for member in members:
        row = lookup[tuple(member['degrees'])]
        assert (row['D_kernel'], row['extent']) == (member['D_kernel'], member['extent'])
    downward, upward, fixed_contract = [], [], []
    for low, row in lookup.items():
        for high, other in lookup.items():
            if low == high or not below(low, high):
                continue
            if row['D_kernel'] and not other['D_kernel']:
                downward.append([low, high])
            if not row['D_kernel'] and other['D_kernel']:
                upward.append([low, high])
            if row['D_kernel']:
                fixed_contract.extend(dict(lower=low, upper=high, edge=edge)
                                      for edge in other['single_internal_contracts']
                                      if edge not in row['single_internal_contracts'])
    # Recheck every fixed-contract failure with the unmodified original driver.
    original = compile_checker(output, 'reduce_original', source.decode())
    failures = []
    for i, challenge in enumerate(fixed_contract):
        checks = []
        for key in ('lower', 'upper'):
            row = lookup[tuple(challenge[key])]
            graph = complete(row['degrees'], anchor)
            block = serialize('monotonicity_' + key, graph).splitlines()
            block[1] = f"{len(graph['adjacency'])} {row['ring']} {row['extent']} {row['D_kernel']}"
            a, b = challenge['edge']
            block[2] = f"1 {row['ring'] + a + 1} {row['ring'] + b + 1}"
            path = output / f'counter-{i}-{key}.conf'
            path.write_text('\n'.join(block) + '\n\n')
            check = run_checker(original, path, args.timeout)
            expected = 26 if key == 'lower' else 0
            assert check.returncode == expected
            assert ('INPUT CONTRACT IS INCORRECT' if key == 'lower' else
                    'Contract confirmed') in check.stdout
            checks.append(dict(side=key, exit_code=check.returncode,
                               input_sha256=sha256(path.read_bytes()).hexdigest()))
        failures.append(dict(**challenge, original_driver_replays=checks))
    core_degrees = [len(anchor['stars'][i]) for i in range(size)]
    candidates = []
    for row in tested:
        if row['D_kernel'] and not row['single_internal_contracts']:
            continue
        def supplied(low):
            return all(a <= b and (a == b or a >= degree + 2)
                       for a, b, degree in zip(low, row['degrees'], core_degrees))
        cover = [m['slot'] for m in members if any(supplied(v) for v in m['variants'])]
        if len(cover) > 1:
            candidates.append(dict(degrees=row['degrees'], slots=cover,
                                   single_contracts=row['single_internal_contracts']))
    report = dict(status='PROGRAM_EVIDENCE_ONLY', anchor_slot=args.anchor_slot,
                  source_sha256=SOURCE_HASH, configurations_sha256=sha256(data).hexdigest(),
                  audit_program_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                  skeleton={k: v for k, v in anchor.items() if k != 'graph'},
                  original_controls=dict(members=len(members), D=len(members)-c_count, C=c_count),
                  ranges=ranges, counts=dict(Counter(
                      'invalid' if not r['admitted'] else 'outside_ring_bound' if not r['tested']
                      else 'D' if not r['D_kernel'] else 'single_C' if r['single_internal_contracts']
                      else 'no_single_C' for r in rows)),
                  D_downward_failures=len(downward), D_upward_failures=len(upward),
                  fixed_contract_downward_failures=failures,
                  boundary_triangle_candidates=candidates, members=members, degree_results=rows,
                  limitations=[
                      'No assertion beyond the tested degree range or the original ring14 bound.',
                      'Zero observed D downward failures is not a universal degree law.',
                      'Single-edge contraction failure does not exclude other reducers.',
                      'Boundary-triangle candidates still need native repair and assembly audits.'],
                  new_oracles=0, independent_certificates_removed=0,
                  elapsed_seconds=round(time.monotonic()-started, 3))
    (output / 'results.json').write_text(json.dumps(report, indent=2) + '\n')
    if args.receipt:
        summary = {k: v for k, v in report.items() if k != 'degree_results'}
        summary['degree_results_sha256'] = sha256(json.dumps(rows, sort_keys=True).encode()).hexdigest()
        args.receipt.write_text(json.dumps(summary, indent=2) + '\n')
    print(json.dumps({k: v for k, v in report.items() if k not in
                     ('skeleton', 'members', 'degree_results', 'boundary_triangle_candidates')}, indent=2))


if __name__ == '__main__':
    main()
