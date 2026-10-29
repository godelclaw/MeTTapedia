#!/usr/bin/env python3
"""Measure and replay the proved degree-seven fan on pinned RSST inputs.

Only the four-five fan at a degree-seven hub is admitted. The matching
and original isomorphism check are reused, with every core degree fixed.
Original software and detailed traces remain external inputs. The complete
Lean assembly and its dependency audit are separate evidence.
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

if not __debug__:
    raise SystemExit('Run without optimization: assertions validate the replay.')


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--rsst', type=Path, required=True)
    parser.add_argument('--traces', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--receipt', type=Path)
    args = parser.parse_args()
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    for name, expected in PINS.items():
        assert digest(args.rsst/name) == expected, name
    original = records((args.rsst/'unavoidable.conf').read_text())
    graph = fan(7, 4)
    assert map_iso(graph, original[23]) is not None
    config = out/'native-fan7.conf'
    config.write_text(serialize('native_fan7_four_fives', graph)+'\n\n')
    source = (args.rsst/'discharge.c').read_text()
    code = '#include <string.h>\n'+source.replace('main(ac, av)', 'reference_main(ac, av)', 1)+C_MAIN
    (out/'match_native_fan7.c').write_text(code)
    exe = out/'match_native_fan7'
    subprocess.run(['gcc','-O2','-std=gnu89','-w',str(out/'match_native_fan7.c'),'-o',str(exe)],check=True)
    reference = json.loads((HERE/'constructor-oracle-measurements.json').read_text())
    totals, sole, closed, by_degree = Counter(), Counter(), Counter(), []
    for degree in range(7, 12):
        trace = args.traces/f'baseline/p{degree}/axles.tsv.gz'
        payload = gzip.decompress(trace.read_bytes())
        expected = next(r['trace_sha256'] for r in reference['traces']
                        if r['degree'] == degree and r['mode'] == 'baseline')
        assert sha256(payload).hexdigest() == expected
        run = subprocess.run([str(exe),str(config)], input=payload,capture_output=True,timeout=180)
        run.check_returncode()
        (out/f'matches-{degree}.tsv').write_bytes(run.stdout)
        count = Counter()
        for row, line in zip(rows(trace),run.stdout.decode().splitlines(),strict=True):
            event, text = line.split('\t')
            assert int(event) == row['event']
            hit = dict(map(int,pair.split(':')) for pair in text.split(',') if pair)
            assert set(hit) <= {0}
            assert bool(hit) == (24 in row['hits'])
            count['baseline_visits'] += 1
            if family_fit(row):
                continue
            fixed = hit.get(0,0) == 1
            count['residual_visits'] += 1
            count['native_fan_upper_matches'] += bool(hit)
            count['native_fan_fixed_matches'] += fixed
            if row['top'] and len(row['hits']) == 1:
                cert = row['hits'][0]
                sole[cert] += 1
                if fixed:
                    closed[cert] += 1
        totals.update(count)
        by_degree.append(dict(hub=degree,**count))
        print(json.dumps(by_degree[-1]),flush=True)
    freed = sorted(c for c,n in sole.items() if closed[c] == n)
    assert freed == [24], (freed,sole[24],closed[24])
    header = (HERE/'constructor_closure_oracle.h').read_text()
    header = header.replace('if (h < 4 && configs)', 'if ((h < 4 || h == 633) && configs)',1)
    anchor = '    if (fo_ready && wheel && (ring <= 14 || fo_wide)) chosen = -2;'
    assert header.count(anchor) == 1
    extra = '''    if (fo_ready && getenv("NATIVE_FAN7_ORACLE") &&
        !strcmp(getenv("NATIVE_FAN7_ORACLE"),"on")) {
        int fixed = 1, v;
        if (SubConf(adj,A->upp,questions[633],edges,scratch)) {
            CheckIso(configs[633],A,scratch,line);
            for (v=configs[633][0][1]+1; v<=configs[633][0][0]; ++v)
                if (A->low[scratch[v]] != A->upp[scratch[v]]) fixed = 0;
            if (fixed) chosen = 633;
        }
    }
'''
    header = header.replace(anchor,extra+anchor)
    (out/'native_fan7_oracle.h').write_text(header)
    instrumented = patch(source).replace('"constructor_closure_oracle.h"','"native_fan7_oracle.h"',1)
    (out/'discharge_native_fan7.c').write_text(instrumented)
    runner = out/'discharge_native_fan7'
    subprocess.run(['gcc','-O2','-std=gnu89','-w','-I',str(out),
                    str(out/'discharge_native_fan7.c'),'-o',str(runner)],check=True)
    allowed = out/'allowed.txt'
    allowed.write_text(''.join(f'{i}\n' for i in range(1,634) if i != 24))
    catalogue = (args.rsst/'unavoidable.conf').read_text().rstrip()+'\n\n'+config.read_text()
    replays = []
    for degree in range(7, 12):
        work = out/f'replay/p{degree}'
        work.mkdir(parents=True,exist_ok=True)
        for name in ['rules',f'present{degree}']:
            target = work/name
            if not target.exists():
                target.symlink_to((args.rsst/name).resolve())
        (work/'unavoidable.conf').write_text(catalogue)
        trace = work/'trace.tsv'
        env = dict(os.environ,CONSTRUCTOR_MODE='ready',NATIVE_FAN7_ORACLE='on',
                   CONSTRUCTOR_ALLOWED=str(allowed),CONSTRUCTOR_TRACE=str(trace))
        start = time.monotonic()
        run = subprocess.run([str(runner),f'present{degree}'],cwd=work,env=env,
                             capture_output=True,text=True,timeout=180)
        (work/'out.txt').write_text(run.stdout)
        (work/'err.txt').write_text(run.stderr)
        verified = run.returncode == 0 and f'present{degree} verified.' in run.stdout
        assert verified, (degree,run.returncode,run.stdout[-1000:],run.stderr[-1000:])
        choices = Counter(r['chosen'] for r in rows(trace))
        assert not choices[24]
        replays.append(dict(hub=degree,exit_code=run.returncode,verified_marker=verified,
            stack_visits=sum(choices.values()),native_fan_uses=choices[634],
            trace_sha256=digest(trace),wall_seconds=round(time.monotonic()-start,3)))
    work = out/'replay/p7'
    env = dict(os.environ,CONSTRUCTOR_MODE='ready',NATIVE_FAN7_ORACLE='off',
               CONSTRUCTOR_ALLOWED=str(allowed),CONSTRUCTOR_TRACE=str(out/'negative.tsv'))
    run = subprocess.run([str(runner),'present7'],cwd=work,env=env,
                         capture_output=True,text=True,timeout=180)
    negative = dict(exit_code=run.returncode,verified_marker='present7 verified.' in run.stdout)
    assert not negative['verified_marker']
    report = dict(evidence='GUARDED_NATIVE_FAN7_PROGRAM_REPLAY',
        theorem='FourColor.ReferenceFanSevenExclusion.exclude',
        source_pins=PINS,script_sha256=digest(Path(__file__)),
        oracle_header_sha256=digest(out/'native_fan7_oracle.h'),
        exact_catalogue_map_bridge=24,all_core_degrees_fixed=True,
        totals=dict(totals),by_degree=by_degree,
        sole_match_certificates_fully_discharged=freed,
        R024_sole_inputs=sole[24],R024_sole_inputs_closed=closed[24],
        lower_degree_scope='Hubs five and six are covered by the complete Lean assembly, not this program replay.',
        replays=replays,oracles_disabled_control=negative,
        scope='Pinned 1997 presentations unchanged; only the proved degree-seven four-five fan is admitted. '
              'The complete-assembly dependency audit supplies certificate-removal credit separately.')
    text = json.dumps(report,indent=2)+'\n'
    if args.receipt:
        args.receipt.write_text(text)
    print(text,end='')


if __name__ == '__main__':
    main()
