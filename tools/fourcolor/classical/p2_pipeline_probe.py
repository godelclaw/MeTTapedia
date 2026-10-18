#!/usr/bin/env python3
"""Replay a hypothetical adjacent-pentagon closer in the classical pipeline.

This reads the pinned Gonthier/Werner presentations in Chris Emery's Lean port.
The existing mathematical attribution and licences remain in the package's
LICENSE. Generated copies of reference checks stay in the requested output
folder. No original RSST program or configuration data is redistributed here.

Most results are native execution of the actual Lean Boolean checkers, not
kernel certificates or a new Four Colour proof. Four small checker facts are
also checked by the kernel. The adjacent-pentagon law remains an unproved
hypothesis; this probe establishes neither that law nor its formal assembly.
"""

import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

from replay_adapters import OPTIONS, REFERENCE_REVISION, capture

# Zero-based indices in the pinned reference's theConfigs and theQuizzes.
HIGH = [3, 6, 12, 16, 17, 21, 22, 35, 36, 46, 48, 49, 57, 58, 72, 73,
        74, 75, 94, 95, 96, 97, 100, 101, 102, 103, 109, 115, 136, 140,
        141, 142, 144, 151, 177, 182, 183, 184, 186, 188, 189, 191, 197,
        199, 217, 218, 222, 223, 228, 255, 280, 297, 333, 355, 358, 379,
        380, 381, 393, 457]
LOW = sorted(set(HIGH + [13, 20]))
INITIAL64 = sorted(set(HIGH + [7, 11, 18, 20]))
MEMBERS = {5: 30, 6: 708, 7: 11763, 8: 11548, 9: 8212, 10: 2580, 11: 571}
LEAVES = {5: 5, 6: 21, 7: 480, 8: 387, 9: 301, 10: 103, 11: 27}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def prelude(degrees):
    imports = '\n'.join(f'import FourColor.Present{n}Defs' for n in degrees)
    return imports + f'''
open FourColor
namespace P2PipelineProbe
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

def highIndices : List Nat := {HIGH}
def lowIndices : List Nat := {LOW}
def initial64 : List Nat := {INITIAL64}
def arities : List QArity := [.qa5, .qa6, .qa7, .qa8, .qa9, .qa10, .qa11]

def addP2 (tree : QuizTree) : QuizTree := arities.foldl (fun t qa =>
  QuizTree.storeQz (quiz3 qa .qa5 .qa5 .ask0 .ask0 .ask0) t) tree

def solver (indices : List Nat) : Part → Bool :=
  redpart (addP2 (quizTreeOf (indices.filterMap fun i => theQuizzes[i]?)))

def high : Part → Bool := solver highIndices
def low : Part → Bool := solver lowIndices
def old64 : Part → Bool := solver initial64
'''


def queries(reference, degree):
    found = []
    for source in sorted((reference / 'FourColor').glob(f'Present{degree}Chk*.lean')):
        for match in re.finditer(r'theorem\s+(c\w+)\s*:\s*([\s\S]*?)=\s*true\s*:=',
                                 source.read_text()):
            found.append((match[1], match[2].strip()))
    if len(found) != MEMBERS[degree] or len({name for name, _ in found}) != len(found):
        raise ValueError(f'Unexpected reference member inventory for degree {degree}')
    return found


def member_source(reference, degrees):
    lines = [prelude(degrees)]
    for degree in degrees:
        qs = queries(reference, degree)
        for start in range(0, len(qs), 100):
            entries = [(name, expr.replace('theRedpart', 'low' if degree < 7 else 'high'))
                       for name, expr in qs[start:start + 100]]
            lines += ['#eval do', '  let values : List (String × Bool) := [',
                      ',\n'.join(f'    ("{name}", {expr})' for name, expr in entries), ']',
                      '  let failed := values.filter (fun (v : String × Bool) => !v.2)',
                      f'  IO.println s!"MEMBERS {degree} {start} {{values.length}} {{failed.length}}"',
                      '  for value in failed do IO.println s!"FAIL {value.1}"',
                      '  unless failed.isEmpty do throw (IO.userError "A member check failed")']
    return '\n'.join(lines) + '\nend P2PipelineProbe\n'


def direct_source():
    imports = '\n'.join(f'import FourColor.Present{n}' for n in range(5, 12))
    base = prelude(range(5, 12)).split('open FourColor', 1)[1]
    return imports + '\nimport Lean\nopen FourColor' + base + r'''
open Lean Elab Command Meta

partial def leafParts (e : Expr) : List Expr :=
  let found := if e.isAppOfArity ``FourColor.succeed_by_reducibility 5 then
      [e.getAppArgs[3]!] else []
  found ++ match e with
  | .app f a => leafParts f ++ leafParts a
  | .lam _ t b _ | .forallE _ t b _ => leafParts t ++ leafParts b
  | .letE _ t v b _ => leafParts t ++ leafParts v ++ leafParts b
  | .mdata _ b | .proj _ _ b => leafParts b
  | _ => []

run_cmd do
  liftTermElabM fun _ => do
    let env ← getEnv
    let mut counts : List Nat := []
    let mut failed : List String := []
    for (name, info) in env.constants.toList do
      if name.toString.startsWith "FourColor.s" then
        if let some value := info.value? true then
          for pExpr in leafParts value do
            let text := name.toString
            let degree := ((text.splitOn ".")[1]!.splitOn "_")[0]!.drop 1 |>.toString.toNat!
            counts := degree :: counts
            if pExpr.hasLooseBVars then
              failed := text :: failed
            else
              let p ← evalExpr Part (mkConst ``FourColor.Part) pExpr
              let ok := if degree < 7 then low p else high p
              unless ok do failed := text :: failed
    let result := Json.mkObj [("degrees", toJson counts), ("failed", toJson failed)]
    logInfo m!"DIRECT_JSON {result.compress}"
    unless failed.isEmpty do throwError "A direct reducibility leaf failed"
end P2PipelineProbe
'''


def kernel_source(reference):
    first = dict(queries(reference, 6))['c6_28_2']
    failed = first.replace('theRedpart', 'old64')
    repaired = first.replace('theRedpart', 'low')
    return prelude([5, 6, 7]) + f'''
theorem retained_count62 : lowIndices.length = 62 := by decide +kernel

theorem initial64_insufficient_at_degree6 : ({failed}) = false := by decide +kernel

theorem corrected62_closes_same_member : ({repaired}) = true := by decide +kernel

theorem selected60_closes_existing_degree7_region : high p7_5836r = true := by
  decide +kernel

#print axioms retained_count62
#print axioms initial64_insufficient_at_degree6
#print axioms corrected62_closes_same_member
#print axioms selected60_closes_existing_degree7_region
end P2PipelineProbe
'''


def source_inventory(reference):
    files = set()
    for degree in range(5, 12):
        files.update((reference / 'FourColor').glob(f'Present{degree}*.lean'))
    for name in ['Part', 'Quiz', 'QuizTree', 'QuizData', 'TheQuizTree', 'RedPart',
                 'HubCap', 'Present', 'Configurations']:
        files.add(reference / f'FourColor/{name}.lean')
    rows = [str(p.relative_to(reference)) + ':' + digest(p) for p in sorted(files)]
    return dict(files=len(rows), sha256=hashlib.sha256('\n'.join(rows).encode()).hexdigest())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for flag in ['reference', 'package', 'mettapedia', 'output']:
        parser.add_argument('--' + flag, type=Path, required=True)
    parser.add_argument('--reference-artifacts', type=Path)
    parser.add_argument('--stage', choices=['all', 'low', 'high', 'direct', 'kernel'], default='all')
    parser.add_argument('--lean', default='lean')
    parser.add_argument('--lake', default='lake')
    args = parser.parse_args()
    reference, package, mettapedia, output = [p.resolve() for p in
        [args.reference, args.package, args.mettapedia, args.output]]
    artifacts = (args.reference_artifacts or Path(os.environ.get(
        'FOURCOLOR_REFERENCE_ARTIFACTS', str(reference / '.lake/build/lib/lean')))).resolve()
    if capture(['git', 'rev-parse', 'HEAD'], reference) != REFERENCE_REVISION:
        raise SystemExit('Reference revision differs from the audited pin')
    if ((reference / 'lean-toolchain').read_text().strip() !=
            (mettapedia / 'lean-toolchain').read_text().strip()):
        raise SystemExit('The input toolchains differ')
    for degree in range(5, 12):
        if not (artifacts / f'FourColor/Present{degree}.olean').is_file():
            raise SystemExit(f'Missing prepared reference Present{degree}')
    output.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ)
    env['LEAN_PATH'] = os.pathsep.join([str(artifacts), capture(
        [args.lake, 'env', 'printenv', 'LEAN_PATH'], package)])
    stages = ['low', 'high', 'direct', 'kernel'] if args.stage == 'all' else [args.stage]
    report = dict(reference_revision=REFERENCE_REVISION, script_sha256=digest(Path(__file__)),
                  compiler_options=OPTIONS, toolchain=(reference / 'lean-toolchain').read_text().strip(),
                  reference_source_inventory=source_inventory(reference),
                  high_selected_indices0=HIGH, global_selected_indices0=LOW,
                  completed=False, stages=[],
                  scope='Boolean pipeline replay under a hypothetical adjacent-pentagon closer; no P2 law or complete conditional Four Colour theorem is proved.')
    for stage in stages:
        source = output / (stage + '.lean')
        if stage in ['low', 'high']:
            source.write_text(member_source(reference, [5, 6] if stage == 'low' else list(range(7, 12))))
        elif stage == 'direct':
            source.write_text(direct_source())
        else:
            source.write_text(kernel_source(reference))
        command = ['timeout', '--signal=TERM', '600s', args.lean, *OPTIONS, str(source)]
        if stage == 'kernel':
            command[command.index(str(source)):command.index(str(source))] = ['-o', str(output / 'kernel.olean')]
        start = time.monotonic()
        log = output / (stage + '.log')
        with log.open('w') as stream:
            result = subprocess.run(command, cwd=package, env=env, text=True,
                                    stdout=stream, stderr=subprocess.STDOUT)
        record = dict(stage=stage, exit_code=result.returncode,
                      frontend_wall_seconds=round(time.monotonic() - start, 3),
                      source_bytes=source.stat().st_size, source_sha256=digest(source), log_sha256=digest(log),
                      evidence='kernel-checked finite facts' if stage == 'kernel' else 'native execution of Lean checkers')
        if result.returncode == 0 and stage in ['low', 'high']:
            counts, failures = Counter(), Counter()
            for degree, _, count, bad in re.findall(r'^MEMBERS (\d+) (\d+) (\d+) (\d+)$', log.read_text(), re.M):
                counts[int(degree)] += int(count)
                failures[int(degree)] += int(bad)
            expected = {n: MEMBERS[n] for n in ([5, 6] if stage == 'low' else range(7, 12))}
            if dict(counts) != expected or any(failures.values()):
                raise SystemExit('Unexpected member results')
            record['members_by_degree'] = dict(counts)
            record['failed_members'] = sum(failures.values())
        if result.returncode == 0 and stage == 'direct':
            match = re.search(r'^DIRECT_JSON (.*)$', log.read_text(), re.M)
            if match is None:
                raise SystemExit('No direct-leaf receipt')
            data = json.loads(match[1])
            counts = Counter(data['degrees'])
            if dict(counts) != LEAVES or data['failed']:
                raise SystemExit('Unexpected direct-leaf results')
            record['direct_leaves_by_degree'] = dict(counts)
            record['failed_direct_leaves'] = 0
        if stage == 'kernel' and result.returncode == 0:
            record['olean_bytes'] = (output / 'kernel.olean').stat().st_size
            record['kernel_facts'] = ['retained_count62', 'initial64_insufficient_at_degree6',
                'corrected62_closes_same_member', 'selected60_closes_existing_degree7_region']
        report['stages'].append(record)
        (output / 'results.json').write_text(json.dumps(report, indent=2) + '\n')
        print(json.dumps(record), flush=True)
        if result.returncode:
            raise SystemExit(result.returncode)
    report['completed'] = True
    (output / 'results.json').write_text(json.dumps(report, indent=2) + '\n')


if __name__ == '__main__':
    main()
