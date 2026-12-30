"""Follow Lean declaration references across the witness selection series.

Run from lean/mettapedia with lake env after building the indexed targets.
"""

import argparse
from collections import deque
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import index


# Select one constant per name in the imported environment. Generated
# equational lemmas can appear in the module data of several imports.
EXTRACT = r"""
open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut seen : NameSet := {}
  for mod in env.header.modules, data in env.header.moduleData do
    if !(`Mettapedia).isPrefixOf mod.module then continue
    for c in data.constants do
      seen := seen.insert c.name
  for n in seen.toArray.qsort Name.lt do
    let some c := env.find? n | throwError "Missing constant {n}"
    let some idx := env.getModuleIdxFor? n | throwError "Missing module for {n}"
    let mod := env.header.moduleNames[idx]!
    let deps := c.getUsedConstantsAsSet
    let used := (deps.toArray.filter fun n => seen.contains n).qsort Name.lt
    let types := c.type.getUsedConstantsAsSet
    let fields := used.toList.map fun n =>
      (if types.contains n then "T" else "V") ++ n.toString
    let k := if let .thmInfo _ := c then "thm" else "other"
    IO.println (String.intercalate "\t" (["TRACE", mod.toString, k, c.name.toString] ++ fields))
"""


def inspect(targets):
    body = "".join(f"import {name}\n" for name in sorted(targets)) + EXTRACT
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "SelectionTrace.lean"
        path.write_text(body, encoding="utf-8")
        run = subprocess.run(["lean", str(path)], cwd=index.PROJECT,
                             stdout=subprocess.PIPE, text=True, encoding="utf-8")
        if run.returncode:
            raise SystemExit(run.stdout or f"Lean exited with {run.returncode}")
        return run.stdout


def parse(text, exports, modules):
    dependencies, files, kinds = {}, {}, {}
    for line in text.splitlines():
        if not line.startswith("TRACE\t"):
            continue
        _, module, kind, name, *references = line.split("\t")
        index.require(kind in ("thm", "other") and name not in files, name)
        index.require(module.startswith("Mettapedia."), module)
        files[name], kinds[name] = module, kind
        deps = dependencies[name] = {}
        for ref in references:
            index.require(len(ref) > 1 and ref[0] in "TV" and ref[1:] not in deps, name)
            deps[ref[1:]] = ref[0]
    index.require(set(modules) <= set(files.values()), "missing indexed modules")
    index.require(all(kinds.get(n) == "thm" for n in exports), "missing audited theorems")
    index.require(all(n in files for refs in dependencies.values() for n in refs),
                  "unresolved project references")
    return dependencies, files, kinds


def walk(graph, name):
    """Breadth-first references with predecessor and reason at each step."""
    paths = {name: None}
    todo = deque([name])
    while todo:
        n = todo.popleft()
        for dep, tag in graph[n].items():
            if dep not in paths:
                paths[dep] = (n, tag)
                todo.append(dep)
    return paths


def route(paths, end):
    if end not in paths:
        return []
    steps = []
    while paths[end]:
        prev, kind = paths[end]
        steps.append((kind, end))
        end = prev
    return [("root", end), *reversed(steps)]


def brief(name):
    return name.removeprefix(index.PREFIX)


def resolve(graph, name):
    if name in graph:
        return name
    candidate = index.PREFIX + name
    index.require(candidate in graph, f"unknown declaration {name}")
    return candidate


# Both positive and negative checks matter. The two selector proofs have
# different dependencies even though their public statements overlap.
CHECKS = [
    ("Trigger.every_length", "Trigger.unrestricted", True),
    ("Trigger.every_length", "PercentRead.corner_count", True),
    ("Trigger.every_length", "LabelCover.affine_complete", False),
    ("Trigger.unrestricted", "Trigger.all_large", True),
    ("Trigger.all_large", "Trigger.local_certificates", True),
    ("Trigger.all_large", "FiberCorner.all_large", True),
    ("FiberCorner.all_large", "PercentRead.corner_count", True),
    ("Trigger.every_length", "Trigger.Lower.many", True),
    ("Trigger.Lower.many", "ProbeProjection.Wiring.faithful_halt", True),
    ("Trigger.every_length", "ProbeProjection.Wiring.faithful_halt", True),
    ("Trigger.every_length", "Trigger.choose_length", True),
    ("Trigger.every_length", "SkipHosts.all_large", False),
    ("Trigger.every_length", "Priced.Private", False),
    ("ArrayCoalition.requests", "ArrayCoalition.cube", True),
    ("ArrayCoalition.requests", "ArrayCoalition.FixedSection.ask", True),
    ("PrefixFormula.all_large", "SkipHosts.all_large", True),
    ("PrefixFormula.all_large", "LabelCover.affine_complete", True),
    ("PrefixFormula.all_large", "ProbeProjection.hard_selector", True),
    ("Trigger.unrestricted", "ProbeProjection.Wiring.cost_iff", True),
    ("Trigger.unrestricted", "Trigger.local_certificates", True),
    ("Trigger.unrestricted", "FiberCorner.all_large", True),
    ("Trigger.unrestricted", "PercentRead.corner_count", True),
    ("Trigger.unrestricted", "SkipHosts.all_large", False),
    ("Trigger.unrestricted", "PercentRead.hundred", False),
    ("Trigger.exponential", "FiberCorner.all_large", True),
    ("TripleCNF.all_large", "RereadGap.all_large", True),
    ("TripleCNF.all_large", "ProbeProjection.Wiring.conservation", True),
    ("PercentRead.hundred", "PercentRead.rich_host", True),
    ("Replication.all_large", "PercentRead.rich_host", True),
    ("PromiseDepth.sharp", "PromiseDepth.eventual_lower", True),
    ("ArrayScale.terms_uniform", "ArrayScale.array_uniform", True),
    ("TwoFamilies.deletion_optimal", "Priced.Private", True),
    ("Trigger.unrestricted", "Priced.Private", False),
]


def check(graph):
    for start, end, expected in CHECKS:
        left, right = resolve(graph, start), resolve(graph, end)
        steps = route(walk(graph, left), right)
        index.require(bool(steps) == expected, f"changed route {start} to {end}")
        print(start, end, len(steps) - 1 if steps else "none", sep="\t")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("names", nargs="*", help="fully qualified or relative declaration names")
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--check", action="store_true", help="test the routes used in the guide")
    modes.add_argument("--to", help="show a shortest reference path from one root to this name")
    modes.add_argument("--edges", action="store_true", help="direct project references from each root")
    modes.add_argument("--audits", action="store_true", help="reachable named checks including each root")
    data = parser.add_mutually_exclusive_group()
    data.add_argument("--write", type=Path, help="save a fresh extraction to a new file")
    data.add_argument("--read", type=Path, help="reuse a local extraction without invoking Lean")
    args = parser.parse_args()
    if (args.check and args.names) or (args.to and len(args.names) != 1):
        parser.error("--check takes no roots and --to needs exactly one root")
    if args.audits and not args.names:
        parser.error("--audits needs at least one root")
    rows, _ = index.load()
    modules = index.index(rows)
    exports = {name: row["id"] for row in rows for name in row["exports"]}
    targets = {name for row in rows for name in row["targets"]}
    text = index.read(args.read) if args.read else inspect(targets)
    graph, files, kinds = parse(text, exports, modules)
    if args.write:
        with args.write.open("x", encoding="utf-8") as f:
            for line in text.splitlines():
                if line.startswith("TRACE\t"):
                    print(line, file=f)
    if args.check:
        check(graph)
        return
    roots = [resolve(graph, name) for name in args.names]
    if args.edges:
        for n in roots or sorted(graph):
            for dep, tag in graph[n].items():
                print(brief(n), tag, brief(dep), sep="\t")
        return
    if not roots:
        print(len(graph), "project constants from", len(set(files.values())), "modules")
        print(sum(k == "thm" for k in kinds.values()), "theorems including", len(exports), "named checks")
        print(sum(map(len, graph.values())), "direct project references")
        return
    for root in roots:
        paths = walk(graph, root)
        if args.to:
            steps = route(paths, resolve(graph, args.to))
            if not steps:
                print("No path in the project reference graph.")
            for tag, name in steps:
                print(tag, brief(name), brief(files[name]), sep="\t")
        elif args.audits:
            for name in paths:
                if name in exports:
                    print(brief(root), exports[name], brief(name), brief(files[name]), sep="\t")
        else:
            print(brief(root), brief(files[root]), len(paths), len({files[n] for n in paths}),
                  len(exports.keys() & paths.keys()), sep="\t")


if __name__ == "__main__":
    main()
