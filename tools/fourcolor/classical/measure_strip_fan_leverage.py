#!/usr/bin/env python3
"""Measure candidate strip/fan laws against the pinned RSST residual trace.

No candidate law is admitted by this measurement. Original RSST software is
supplied separately and kept outside the repository. Exact geometry, the
original matching and isomorphism checks, and all lower-degree branches remain
distinct from a proof of reducibility or a complete-assembly dependency audit.
"""

import argparse
from collections import Counter, defaultdict
from itertools import product
import json
from pathlib import Path
import subprocess
import time

from audit_capped_triangle_strip import from_faces, geometry, map_iso, verify_rotations
from configuration_map_isomorphism import records
from replay_capped_strip_dreducibility import admissible
from replay_constructor_oracles import PINS, digest, family_fit, patch, rows

HERE = Path(__file__).resolve().parent

if not __debug__:
    raise SystemExit('Run without Python optimization: assertions validate the measurement.')


def fan(n, k, extra=0):
    """Free completion of a hub with a path of k prescribed neighbours."""
    assert 7 <= n <= 11 and n-3 <= k <= n-1 and extra in (0, 1)
    boundary = list(range(k+1))
    faces = [[0, i, i+1] for i in range(1, k)]
    degree = [n]+[5]*k
    if extra:
        degree[k-1] += 1
    internal = [k, 2]+[3]*(k-2)+[2]
    external = [a-b for a, b in zip(degree, internal)]
    parent = list(range(k+1))

    def find(i):
        if parent[i] != i:
            parent[i] = find(parent[i])
        return parent[i]

    for i, count in enumerate(external):
        if count == 1:
            parent[find(i)] = find((i-1) % len(boundary))
    names = {find(i): len(boundary)+j
             for j, i in enumerate(dict.fromkeys(find(v) for v in boundary))}
    hats = [names[find(i)] for i in boundary]
    fresh = len(boundary)+len(names)
    ring = []
    for i, v in enumerate(boundary):
        path = [hats[(i-1) % len(boundary)]]
        for _ in range(max(0, external[i]-2)):
            path.append(fresh)
            fresh += 1
        path.append(hats[i])
        if external[i] != 1:
            ring.extend(path[:-1])
            faces.extend([[v, a, b] for a, b in zip(path, path[1:])])
        else:
            assert path[0] == path[1]
        faces.append([(i+1) % len(boundary), v, hats[i]])
    faces.append(ring[::-1])
    labels = {v: i for i, v in enumerate(ring+boundary)}
    graph = from_faces([[labels[v] for v in f] for f in faces],
                       list(range(len(ring))))
    graph['core'] = [labels[v] for v in boundary]
    assert len(ring) == n+1+extra
    assert all(len(graph['adjacency'][labels[v]]) == degree[v] for v in boundary)
    return graph


def serialize(name, graph):
    ring, count = len(graph['ring']), len(graph['adjacency'])
    assert graph['ring'] == list(range(ring)) and count < 27
    stars = graph['stars']
    first = stars[0]
    shift = first.index(1)
    reverse = first[shift-1] != ring-1
    lines = [name, f'{count} {ring} 0 0', '0']
    for v in range(count):
        ns = stars[v][::-1] if reverse else stars[v][:]
        if v < ring:
            shift = ns.index((v+1) % ring)
            ns = ns[shift:]+ns[:shift]
            assert ns[-1] == (v-1) % ring
        lines.append(f'{v+1} {len(ns)} '+' '.join(str(w+1) for w in ns))
    lines.extend(' '.join('0' for _ in range(min(8, count-i))) for i in range(0, count, 8))
    return '\n'.join(lines)+'\n'


def candidates():
    result = []
    for t in range(3, 9):
        for letters in product('LR', repeat=t-2):
            turns = ''.join(letters)
            if admissible(turns):
                graph = geometry(turns)
                verify_rotations(graph)
                result.append((dict(kind='strip', name=f'strip_t{t}_{turns}',
                                    triangles=t, turns=turns), graph))
    assert len(result) == 64
    for n in range(7, 12):
        for k in range(n-3, n):
            result.append((dict(kind='pure_fan', name=f'fan_n{n}_k{k}',
                                hub=n, petals=k), fan(n, k)))
        result.append((dict(kind='contract_fan', name=f'fan_n{n}_one6',
                            hub=n, petals=n-3), fan(n, n-3, 1)))
    return result


def hypothetical_replay(args, out, metadata, report):
    """Test dependency removal under explicitly unproved family hypotheses."""
    source = (args.rsst/'discharge.c').read_text()
    assert '#define CONFS      640' in source
    source = source.replace('#define CONFS      640', '#define CONFS      768', 1)
    source = patch(source).replace('"constructor_closure_oracle.h"',
                                   '"potential_closure_oracle.h"', 1)
    assert source.count('      Radius(*conf);') == 1
    # GetQuestion is checked on every generated template by the separate
    # matcher. The original radius guard remains unchanged on original data.
    source = source.replace('      Radius(*conf);',
                            '      if (noconf < 633) Radius(*conf);', 1)
    header = (HERE/'constructor_closure_oracle.h').read_text()
    header = header.replace('if (h < 4 && configs)', 'if ((h < 4 || h >= 633) && configs)', 1)
    anchor = '    if (fo_ready && wheel && (ring <= 14 || fo_wide)) chosen = -2;'
    assert header.count(anchor) == 1
    kinds = [0 if m['kind']=='strip' else 1 if m['kind']=='pure_fan' else 2 for m in metadata]
    extra = '''    if (fo_ready) {
        static int kind[] = {KINDS};
        const char *mode=getenv("POTENTIAL_MODE");
        int k;
        for (i=0;i<count;++i) if (hits[i]>=633) {
            k=kind[hits[i]-633];
            if ((k==0 && (!strcmp(mode,"strip") || !strcmp(mode,"both"))) ||
                (k==1 && (!strcmp(mode,"pure_fan") || !strcmp(mode,"both")))) {
                chosen=hits[i]; break;
            }
        }
    }
'''.replace('KINDS', ','.join(map(str,kinds)))
    header = header.replace(anchor, extra+anchor)
    (out/'potential_closure_oracle.h').write_text(header)
    (out/'discharge_potential.c').write_text(source)
    exe = out/'discharge_potential'
    subprocess.run(['gcc','-O2','-std=gnu89','-w','-I',str(out),
                    str(out/'discharge_potential.c'),'-o',str(exe)],check=True)
    import gzip
    import os
    catalogue = (args.rsst/'unavoidable.conf').read_text().rstrip()+'\n\n'
    catalogue += (out/'candidate-families.conf').read_text()
    outputs = {}
    for mode in ['strip','pure_fan','both']:
        removed = set(report['sole_match']['strip' if mode=='strip' else
                       'pure_fan' if mode=='pure_fan' else 'strip_and_pure_fan']['all_sole_inputs_upper_matched'])
        allowed = out/f'allowed-{mode}.txt'
        allowed.write_text(''.join(f'{i}\n' for i in range(1,634) if i not in removed))
        originals = Counter()
        families = Counter()
        outputs[mode] = dict(disabled_original_slots=sorted(removed), by_degree=[])
        for d in range(7,12):
            work = out/f'hypothetical-{mode}/p{d}'
            work.mkdir(parents=True,exist_ok=True)
            for name in ['rules',f'present{d}']:
                target=work/name
                if not target.exists():
                    target.symlink_to((args.rsst/name).resolve())
            (work/'unavoidable.conf').write_text(catalogue)
            trace=work/'axles.tsv'
            env=dict(os.environ,CONSTRUCTOR_MODE='ready',POTENTIAL_MODE=mode,
                     CONSTRUCTOR_ALLOWED=str(allowed),CONSTRUCTOR_TRACE=str(trace))
            start=time.monotonic()
            result=subprocess.run([str(exe),f'present{d}'],cwd=work,env=env,
                                  capture_output=True,text=True,timeout=180)
            seconds=time.monotonic()-start
            (work/'out.txt').write_text(result.stdout)
            (work/'err.txt').write_text(result.stderr)
            verified=result.returncode==0 and f'present{d} verified.' in result.stdout
            visited=0
            for row in rows(trace):
                visited+=1
                if 4 < row['chosen'] <= 633:
                    originals[row['chosen']]+=1
                elif row['chosen']>633:
                    families[metadata[row['chosen']-634]['kind']]+=1
            compressed=trace.with_suffix('.tsv.gz')
            with compressed.open('wb') as raw:
                with gzip.GzipFile(filename='',mode='wb',fileobj=raw,mtime=0) as stream:
                    stream.write(trace.read_bytes())
            trace.unlink()
            outputs[mode]['by_degree'].append(dict(hub=d, verified_marker=verified,
                exit_code=result.returncode, stack_visits=visited,
                trace_sha256=digest(compressed), wall_seconds=round(seconds,3)))
            print(json.dumps(dict(hypothetical_mode=mode,hub=d,verified=verified,stack_visits=visited)),flush=True)
            if not verified:
                break
        expected_originals = set(range(5,634)) - {8,12,19,21} - removed
        all_pass = (all(r['verified_marker'] for r in outputs[mode]['by_degree'])
                    and len(outputs[mode]['by_degree'])==5)
        if all_pass:
            assert set(originals) == expected_originals
        outputs[mode].update(original_slots_used_count=len(originals),
            retained_slots_match_screen=all_pass and set(originals)==expected_originals,
            candidate_family_semireductions=dict(families),
            all_five_pass=all_pass,
            original_certificates_removed=0,
            scope='Conditional program replay with unproved family oracles; no new Lean coverage theorem.')
        # Removing the candidate oracles while leaving these slots disabled
        # must reject. Require the success marker, not just status zero.
        work = out/f'hypothetical-{mode}/p7'
        env = dict(os.environ,CONSTRUCTOR_MODE='ready',POTENTIAL_MODE='none',
                   CONSTRUCTOR_ALLOWED=str(allowed),
                   CONSTRUCTOR_TRACE=str(out/f'negative-{mode}.tsv'))
        result = subprocess.run([str(exe),'present7'],cwd=work,env=env,
                                capture_output=True,text=True,timeout=30)
        assert 'present7 verified.' not in result.stdout
        (out/f'negative-{mode}.out').write_text(result.stdout+result.stderr)
        outputs[mode]['oracles_disabled_control_rejects']=True
        outputs[mode]['oracles_disabled_exit_code']=result.returncode
    report['hypothetical_replay']=outputs


C_MAIN = r'''
int main(int argc, char **argv)
{
    static tp_confmat configurations[128];
    static tp_question questions[128];
    static tp_adjmat adj;
    static tp_edgelist edges;
    static tp_vertices image;
    tp_axle A;
    FILE *f;
    char line[8192], *p, *end;
    int count=0, i, j, v, seen[VERTS], event, fixed;
    if (argc != 2 || !(f=fopen(argv[1],"r"))) return 80;
    while (!ReadConf(configurations[count], f, NULL)) {
        GetQuestion(configurations[count], questions[count]);
        memset(seen,0,sizeof(seen));
        seen[questions[count][0].z]=1;
        seen[questions[count][1].z]=1;
        for (i=2; questions[count][i].u>=0; ++i) {
            if (i>=VERTS-1 || !seen[questions[count][i].u] ||
                !seen[questions[count][i].v]) return 81;
            seen[questions[count][i].z]=1;
        }
        for (v=configurations[count][0][1]+1; v<=configurations[count][0][0]; ++v)
            if (!seen[v]) return 82;
        ++count;
        if (count>=128) return 83;
    }
    fclose(f);
    while (fgets(line,sizeof(line),stdin)) {
        event=atoi(line);
        p=strrchr(line,'\t');
        if (!p) return 84;
        ++p;
        for (v=0; v<CARTVERT; ++v) A.low[v]=A.upp[v]=INFTY;
        for (v=0; *p && *p!='\n'; ++v) {
            if (v>=CARTVERT) return 85;
            A.low[v]=strtol(p,&end,10);
            if (*end!=':') return 86;
            A.upp[v]=strtol(end+1,&end,10);
            p=end;
            if (*p==',') ++p;
        }
        if (v!=5*A.low[0]+1) return 87;
        Getadjmat(&A,adj);
        GetEdgelist(&A,edges);
        printf("%d\t",event);
        for (j=0; j<count; ++j)
            if (SubConf(adj,A.upp,questions[j],edges,image)) {
                CheckIso(configurations[j],&A,image,-1);
                fixed=1;
                for (v=configurations[j][0][1]+1; v<=configurations[j][0][0]; ++v)
                    if (A.low[image[v]]!=A.upp[image[v]]) fixed=0;
                printf("%d:%d,",j,fixed);
            }
        putchar('\n');
    }
    return 0;
}
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rsst', type=Path, required=True)
    parser.add_argument('--traces', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--hypothetical-replay', action='store_true',
                        help='Also disable screened original slots and replay lower-degree branches under unproved family assumptions.')
    parser.add_argument('--receipt', type=Path,
                        help='Write the path-free aggregate report to this file.')
    args = parser.parse_args()
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    source = args.rsst/'discharge.c'
    for name, expected in PINS.items():
        assert digest(args.rsst/name) == expected, f'Unpinned RSST input: {name}'
    templates = candidates()
    metadata = [meta for meta, _ in templates]
    original = records((args.rsst/'unavoidable.conf').read_text())
    bridge_ids = [7,13,14,17,18,22,24,26,324,327,567,570,622,623,633]
    bridges = {c: [i for i, (_,g) in enumerate(templates)
                   if map_iso(g,original[c-1]) is not None] for c in bridge_ids}
    assert all(bridges.values())
    config = out/'candidate-families.conf'
    config.write_text('\n'.join(serialize(meta['name'], graph) for meta, graph in templates)+'\n\n')
    assert len(metadata) < 128
    code = source.read_text().replace('main(ac, av)', 'reference_main(ac, av)', 1)
    code = '#include <string.h>\n'+code+C_MAIN
    (out/'match_candidates.c').write_text(code)
    exe = out/'match_candidates'
    subprocess.run(['gcc','-O2','-std=gnu89','-w',str(out/'match_candidates.c'),'-o',str(exe)], check=True)
    started = time.monotonic()
    report = dict(evidence='CANDIDATE_LEVERAGE_NOT_REDUCIBILITY_PROOF',
                  source_sha256=digest(source), script_sha256=digest(Path(__file__)),
                  family_input_sha256=digest(config), templates=metadata,
                  exact_catalogue_map_bridges=bridges,
                  original_certificates_removed=0, by_degree=[])
    totals = Counter()
    sole = defaultdict(Counter)
    sole_closed = defaultdict(lambda: defaultdict(Counter))
    modes = ['strip','pure_fan','contract_fan','strip_and_pure_fan','all']
    for d in range(7, 12):
        trace = args.traces/f'baseline/p{d}/axles.tsv.gz'
        import gzip
        payload = gzip.decompress(trace.read_bytes())
        from hashlib import sha256
        reference = json.loads((HERE/'constructor-oracle-measurements.json').read_text())
        expected_trace = next(r['trace_sha256'] for r in reference['traces']
                              if r['degree']==d and r['mode']=='baseline')
        assert sha256(payload).hexdigest() == expected_trace
        result = subprocess.run([str(exe),str(config)],input=payload,capture_output=True,timeout=180)
        (out/f'matches-{d}.tsv').write_bytes(result.stdout)
        (out/f'matches-{d}.err').write_bytes(result.stderr)
        result.check_returncode()
        matches = result.stdout.decode().splitlines()
        counts = Counter()
        for row, line in zip(rows(trace), matches, strict=True):
            event, text = line.split('\t')
            assert int(event) == row['event']
            hits = {int(a): int(b) for pair in text.split(',') if pair for a,b in [pair.split(':')]}
            for c, indices in bridges.items():
                assert (c in row['hits']) == bool(set(indices)&hits.keys()), (d,row['event'],c)
            counts['baseline_visits'] += 1
            if family_fit(row):
                continue
            counts['residual_visits'] += 1
            kinds = {metadata[h]['kind'] for h in hits}
            fixed = {metadata[h]['kind'] for h,v in hits.items() if v}
            eligible = dict(strip='strip' in kinds, pure_fan='pure_fan' in kinds,
                            contract_fan=bool(kinds & {'pure_fan','contract_fan'}),
                            strip_and_pure_fan=bool(kinds & {'strip','pure_fan'}), all=bool(kinds))
            for mode in modes:
                counts[f'{mode}_upper_fit_visits'] += eligible[mode]
            for kind in ['strip','pure_fan','contract_fan']:
                counts[f'{kind}_fixed_fit_visits'] += kind in fixed
            if row['top'] and len(row['hits']) == 1:
                cert = row['hits'][0]
                sole[d][cert] += 1
                for mode in modes:
                    sole_closed[mode][d][cert] += eligible[mode]
        totals.update(counts)
        report['by_degree'].append(dict(hub=d,trace_sha256=digest(trace),**counts))
        print(json.dumps(dict(hub=d,**counts)),flush=True)
    total_sole = Counter()
    for counts in sole.values():
        total_sole.update(counts)
    assert len(total_sole) == 625
    report['totals'] = dict(totals)
    report['sole_match'] = {}
    for mode in modes:
        closed = Counter()
        for counts in sole_closed[mode].values():
            closed.update(counts)
        freed = [c for c in sorted(total_sole) if closed[c] == total_sole[c]]
        report['sole_match'][mode] = dict(all_sole_inputs_upper_matched=freed,
            certificates_still_have_a_sole_witness=625-len(freed),
            sole_inputs=sum(total_sole.values()), sole_inputs_upper_matched=sum(closed.values()),
            scope='Necessary dependency screen only; lower-degree branches and new selections require replay.')
    if args.hypothetical_replay:
        hypothetical_replay(args,out,metadata,report)
    report['wall_seconds'] = round(time.monotonic()-started,3)
    report['controls'] = dict(all_original_source_pins_match=True,
        all_190147_baseline_trace_rows_pinned=True,
        candidate_questions_visit_every_core_vertex=True,
        every_candidate_fit_passes_original_isomorphism_check=True,
        original_catalogue_matches_agree_at_every_row=True)
    (out/'leverage.json').write_text(json.dumps(report,indent=2)+'\n')
    if args.receipt:
        args.receipt.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report['sole_match'],indent=2),flush=True)


if __name__ == '__main__':
    main()
