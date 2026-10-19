#!/usr/bin/env python3
"""Replay conditional P3 leverage with separately supplied 1997 RSST sources.

Only this independently written instrumentation is redistributed. The original
research-use sources, data and generated derivatives remain in the requested
output directory. This is an unverified C experiment, not a Lean theorem or
an unconditional reduction in the configuration catalogue.
"""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
LAW = 100000


def instrument(source, indices=None):
    enabled = set(range(633)) if indices is None else set(indices)
    kept = ','.join(str(int(i in enabled)) for i in range(633))
    marker = '\nmain(ac, av)\n'
    assert source.count(marker) == 1
    source = source.replace(marker, f'\nstatic const unsigned char kept[633] = {{{kept}}};\n'+marker)
    start = source.index('      for (h = 0; h < noconf; ++h)')
    end = source.index('      if (h == noconf)', start)
    assert source[start:end].count('SubConf(') == 1
    close = 'if (forced) continue;' if indices is not None else ''
    block = r'''
      {
        int hh, first = -1, degree = B->low[0], u, v, w, forced = 0;
        static tp_vertices other_image;
        fprintf(stderr, "AX %d", lineno);
        for (hh = 0; hh < noconf; ++hh) {
          if (kept[hh] && SubConf(adjmat, B->upp, redquestions[hh], edgelist,
                                  first < 0 ? image : other_image)) {
            fprintf(stderr, " %d", hh);
            if (first < 0) first = hh;
          }
        }
        for (u = 1; u <= 5*degree && !forced; ++u) {
          if (B->low[u] != 5 || B->upp[u] != 5) continue;
          if (u > 2*degree && B->low[(u-1)%degree+1] != B->upp[(u-1)%degree+1]) continue;
          for (v = u+1; v <= 5*degree && !forced; ++v) {
            if (B->low[v] != 5 || B->upp[v] != 5) continue;
            if (v > 2*degree && B->low[(v-1)%degree+1] != B->upp[(v-1)%degree+1]) continue;
            if (adjmat[u][v] < 0 && adjmat[v][u] < 0) continue;
            for (w = v+1; w <= 5*degree && !forced; ++w) {
              if (B->low[w] != 5 || B->upp[w] != 5) continue;
              if (w > 2*degree && B->low[(w-1)%degree+1] != B->upp[(w-1)%degree+1]) continue;
              if (adjmat[u][w] < 0 && adjmat[w][u] < 0) continue;
              if (adjmat[v][w] < 0 && adjmat[w][v] < 0) continue;
              forced = 1;
            }
          }
        }
        if (forced) fprintf(stderr, " 100000");
        fprintf(stderr, "\n");
        CLOSE_P3
        h = first < 0 ? noconf : first;
        if (first >= 0) SubConf(adjmat, B->upp, redquestions[h], edgelist, image);
      }
'''
    return source[:start]+block.replace('CLOSE_P3', close)+source[end:]


def replay(source_dir, output, selected, pins):
    assert output.resolve() != source_dir.resolve()
    files = ['discharge.c', 'rules', 'unavoidable.conf']+[f'present{d}' for d in range(7, 12)]
    actual_pins = {name: hashlib.sha256((source_dir/name).read_bytes()).hexdigest() for name in files}
    assert actual_pins == pins, 'The supplied sources differ from the recorded versions.'
    output.mkdir(parents=True, exist_ok=True)
    compiler = shutil.which('cc')
    assert compiler is not None
    all_rows, selected_rows, baseline_selected = [], [], set()
    summaries = []
    for mode, indices in (('baseline', None), ('P3', selected)):
        work = output/mode
        work.mkdir(exist_ok=True)
        text = instrument((source_dir/'discharge.c').read_text(), indices)
        generated = work/'instrumented.c'
        generated.write_text(text)
        binary = work/'discharge'
        compile_run = subprocess.run([compiler, '-O2', '-std=gnu89', str(generated), '-o', str(binary)],
                                     text=True, capture_output=True)
        (work/'compiler.log').write_text(compile_run.stdout+compile_run.stderr)
        compile_run.check_returncode()
        for degree in range(7, 12):
            directory = work/f'hub{degree}'
            directory.mkdir(exist_ok=True)
            for name in ['rules', 'unavoidable.conf', f'present{degree}']:
                shutil.copyfile(source_dir/name, directory/name)
            stdout_path, stderr_path = directory/'checker.out', directory/'axles.txt'
            with stdout_path.open('w') as stdout, stderr_path.open('w') as stderr:
                process = subprocess.run([str(binary.resolve()), f'present{degree}'],
                                         cwd=directory, stdout=stdout, stderr=stderr)
            # Original failures exit with a line number modulo256. Both the
            # return code and the literal terminal verification are required.
            assert process.returncode == 0
            assert f'present{degree} verified.' in stdout_path.read_text()
            rows, forced = 0, 0
            for line in stderr_path.read_text().splitlines():
                if not line.startswith('AX '):
                    continue
                values = list(map(int, line.split()[2:]))
                assert values
                rows += 1
                forced += LAW in values
                if mode == 'baseline':
                    baseline_selected.add(min(x for x in values if x < LAW))
                    all_rows.append(values)
                else:
                    selected_rows.append(values)
            summaries.append({'mode': mode, 'degree': degree, 'axles': rows,
                              'P3_forced': forced, 'presentation_verified': True})
    assert len(baseline_selected) == 629
    assert all(LAW in row or set(row) & set(selected) for row in all_rows)
    actual_selected = {min(row) for row in selected_rows if LAW not in row}
    assert actual_selected == set(selected)
    return {'schema': 1, 'evidence': 'UNVERIFIED_C_COUNTERFACTUAL_PIPELINE_REPLAY',
            'source_pins': actual_pins,
            'hypothetical_law': 'No three pairwise-adjacent exact degree-five vertices.',
            'law_proved': False, 'retained_indices0': selected,
            'baseline_high_hub_configurations': len(baseline_selected),
            'conditional_high_hub_configurations': len(selected),
            'fresh_actual_selected_configurations': len(actual_selected),
            'fresh_Reduce_rows': len(selected_rows), 'runs': summaries,
            'minimum_claimed': False, 'low_hubs_5_and_6_checked': False,
            'Lean_conditional_P3_endpoint': False,
            'unconditional_catalogue_entries_removed': 0}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source-dir', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--check', type=Path, default=HERE/'p3-leverage.json')
    parser.add_argument('--write-receipt', type=Path)
    args = parser.parse_args()
    expected = json.loads(args.check.read_text())
    result = replay(args.source_dir, args.output, expected['retained_indices0'], expected['source_pins'])
    if args.write_receipt:
        args.write_receipt.write_text(json.dumps(result, indent=2)+'\n')
    else:
        assert result == expected
    print(json.dumps({k: v for k, v in result.items() if k not in ('retained_indices0', 'source_pins')}, indent=2))


if __name__ == '__main__':
    main()
