#!/usr/bin/env python3
"""Replay four admitted fan graphs on the unchanged pinned RSST presentations.

R024 has a native certificate-free reduction. R324, R567 and R622 use
the shared boundary-triangle law with retained one-six contraction bases.
This program measures exact graph fits and sole-match obligations; the
separate complete Lean dependency audit supplies deletion credit.
Original research software and full traces remain external inputs.
"""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
from pathlib import Path
import gzip
import json
import os
import subprocess
import time

from configuration_map_isomorphism import records
from audit_capped_triangle_strip import map_iso
from measure_strip_fan_leverage import fan, serialize, C_MAIN
from replay_constructor_oracles import PINS, digest, family_fit, patch, rows

HERE = Path(__file__).resolve().parent
FAMILIES = [(7,24),(8,324),(9,567),(10,622)]

if not __debug__:
    raise SystemExit('Run without optimization: assertions validate the replay.')


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--rsst',type=Path,required=True)
    parser.add_argument('--traces',type=Path,required=True)
    parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--receipt',type=Path)
    args = parser.parse_args()
    out = args.output.resolve()
    out.mkdir(parents=True,exist_ok=True)
    for name,expected in PINS.items():
        assert digest(args.rsst/name) == expected,name
    original = records((args.rsst/'unavoidable.conf').read_text())
    graphs = [fan(d,d-3) for d,_ in FAMILIES]
    for graph,(_,slot) in zip(graphs,FAMILIES,strict=True):
        assert map_iso(graph,original[slot-1]) is not None,slot
    config = out/'fan-degree-contract.conf'
    config.write_text('\n\n'.join(serialize('fan_'+str(d),g)
                                 for (d,_),g in zip(FAMILIES,graphs,strict=True))+'\n\n')
    source = (args.rsst/'discharge.c').read_text()
    code = '#include <string.h>\n'+source.replace('main(ac, av)','reference_main(ac, av)',1)+C_MAIN
    (out/'match_fan_degree_contract.c').write_text(code)
    exe = out/'match_fan_degree_contract'
    subprocess.run(['gcc','-O2','-std=gnu89','-w',str(out/'match_fan_degree_contract.c'),
                    '-o',str(exe)],check=True)
    reference = json.loads((HERE/'constructor-oracle-measurements.json').read_text())
    totals,sole,closed = Counter(),Counter(),Counter()
    by_degree = []
    slot_of = dict(enumerate(slot for _,slot in FAMILIES))
    for degree in range(7,12):
        trace = args.traces/f'baseline/p{degree}/axles.tsv.gz'
        payload = gzip.decompress(trace.read_bytes())
        expected = next(r['trace_sha256'] for r in reference['traces']
                        if r['degree'] == degree and r['mode'] == 'baseline')
        assert sha256(payload).hexdigest() == expected
        run = subprocess.run([str(exe),str(config)],input=payload,capture_output=True,timeout=180)
        run.check_returncode()
        (out/f'matches-{degree}.tsv').write_bytes(run.stdout)
        count,matched = Counter(),Counter()
        for row,line in zip(rows(trace),run.stdout.decode().splitlines(),strict=True):
            event,text = line.split('\t')
            assert int(event) == row['event']
            hit = dict(map(int,p.split(':')) for p in text.split(',') if p)
            assert set(hit) <= set(slot_of)
            for i,slot in slot_of.items():
                assert (i in hit) == (slot in row['hits']),(degree,slot,row['event'])
            count['baseline_visits'] += 1
            if family_fit(row):
                continue
            fixed = {slot_of[i] for i,flag in hit.items() if flag == 1}
            count['residual_visits'] += 1
            count['fan_fixed_visits'] += bool(fixed)
            matched.update(fixed)
            if row['top'] and len(row['hits']) == 1:
                slot = row['hits'][0]
                sole[slot] += 1
                if fixed:
                    closed[slot] += 1
        totals.update(count)
        by_degree.append(dict(hub=degree,**count,fixed_matches_by_slot=dict(matched)))
        print(json.dumps(by_degree[-1]),flush=True)
    freed = sorted(c for c,n in sole.items() if closed[c] == n)
    assert freed == [24,324,567,622],freed
    header = (HERE/'constructor_closure_oracle.h').read_text()
    header = header.replace('if (h < 4 && configs)',
                            'if ((h < 4 || (h >= 633 && h < 637)) && configs)',1)
    anchor = '    if (fo_ready && wheel && (ring <= 14 || fo_wide)) chosen = -2;'
    assert header.count(anchor) == 1
    extra = '''    if (fo_ready && getenv("FAN_DEGREE_CONTRACT_ORACLE") &&
        !strcmp(getenv("FAN_DEGREE_CONTRACT_ORACLE"),"on")) {
        int candidate, fixed, v;
        for (candidate=633; candidate<637; ++candidate) {
            if (!SubConf(adj,A->upp,questions[candidate],edges,scratch)) continue;
            CheckIso(configs[candidate],A,scratch,line);
            fixed=1;
            for (v=configs[candidate][0][1]+1; v<=configs[candidate][0][0]; ++v)
                if (A->low[scratch[v]] != A->upp[scratch[v]]) fixed=0;
            if (fixed) { chosen=candidate; break; }
        }
    }
'''
    header = header.replace(anchor,extra+anchor)
    (out/'fan_degree_contract_oracle.h').write_text(header)
    instrumented = patch(source).replace('"constructor_closure_oracle.h"',
                                         '"fan_degree_contract_oracle.h"',1)
    (out/'discharge_fan_degree_contract.c').write_text(instrumented)
    runner = out/'discharge_fan_degree_contract'
    subprocess.run(['gcc','-O2','-std=gnu89','-w','-I',str(out),
                    str(out/'discharge_fan_degree_contract.c'),'-o',str(runner)],check=True)
    allowed = out/'allowed.txt'
    omitted = {24,324,567,622}
    allowed.write_text(''.join(f'{i}\n' for i in range(1,634) if i not in omitted))
    catalogue = (args.rsst/'unavoidable.conf').read_text().rstrip()+'\n\n'+config.read_text()
    replays = []
    for degree in range(7,12):
        work = out/f'replay/p{degree}'
        work.mkdir(parents=True,exist_ok=True)
        for name in ['rules',f'present{degree}']:
            target = work/name
            if not target.exists():target.symlink_to((args.rsst/name).resolve())
        (work/'unavoidable.conf').write_text(catalogue)
        trace = work/'trace.tsv'
        env = dict(os.environ,CONSTRUCTOR_MODE='ready',FAN_DEGREE_CONTRACT_ORACLE='on',
                   CONSTRUCTOR_ALLOWED=str(allowed),CONSTRUCTOR_TRACE=str(trace))
        start = time.monotonic()
        run = subprocess.run([str(runner),f'present{degree}'],cwd=work,env=env,
                             capture_output=True,text=True,timeout=180)
        (work/'out.txt').write_text(run.stdout);(work/'err.txt').write_text(run.stderr)
        verified = run.returncode == 0 and f'present{degree} verified.' in run.stdout
        assert verified,(degree,run.returncode,run.stdout[-1000:],run.stderr[-1000:])
        choices = Counter(r['chosen'] for r in rows(trace))
        assert not any(choices[i] for i in omitted)
        replays.append(dict(hub=degree,exit_code=run.returncode,verified_marker=verified,
            stack_visits=sum(choices.values()),
            fan_uses_by_slot={slot:choices[634+i] for i,(_,slot) in enumerate(FAMILIES)},
            trace_sha256=digest(trace),wall_seconds=round(time.monotonic()-start,3)))
    work = out/'replay/p7'
    env = dict(os.environ,CONSTRUCTOR_MODE='ready',FAN_DEGREE_CONTRACT_ORACLE='off',
               CONSTRUCTOR_ALLOWED=str(allowed),CONSTRUCTOR_TRACE=str(out/'negative.tsv'))
    run = subprocess.run([str(runner),'present7'],cwd=work,env=env,
                         capture_output=True,text=True,timeout=180)
    negative = dict(exit_code=run.returncode,verified_marker='present7 verified.' in run.stdout)
    assert not negative['verified_marker']
    result = dict(evidence='GUARDED_BOUNDED_FAN_CONTRACT_PROGRAM_REPLAY',
        source_pins=PINS,script_sha256=digest(Path(__file__)),
        oracle_header_sha256=digest(out/'fan_degree_contract_oracle.h'),
        exact_catalogue_map_bridges=[slot for _,slot in FAMILIES],all_core_degrees_fixed=True,
        totals=dict(totals),by_degree=by_degree,
        sole_match_certificates_fully_discharged=freed,
        sole_inputs={slot:sole[slot] for _,slot in FAMILIES},
        sole_inputs_closed={slot:closed[slot] for _,slot in FAMILIES},
        newly_discharged_slots_relative_to_native_fan7=[324,567,622],
        retained_reference_bases_for_degree_step=[26,327,570,623],
        lower_degree_scope='Hubs five and six are covered by the complete Lean assembly.',
        replays=replays,oracles_disabled_control=negative,
        scope='Pinned 1997 rules and presentations unchanged; four admitted fixed-degree fan graphs. '
              'The complete Lean assembly audit supplies deletion credit, not this program.')
    text = json.dumps(result,indent=2)+'\n'
    if args.receipt:args.receipt.write_text(text)
    print(text,end='')


if __name__ == '__main__':main()
