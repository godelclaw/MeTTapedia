"""Cross-check the proof index and locate builds, imports and finite controls."""

import argparse
import ast
import csv
from pathlib import Path
import re
import subprocess
import sys


HERE = Path(__file__).resolve().parent
ISOLATION = HERE.parent
AUDITS = ISOLATION.parents[2]
ROOT = AUDITS.parents[1]
PROJECT = ROOT / "lean/mettapedia"
PREFIX = "Mettapedia.Combinatorics.WitnessRigidity."
SOURCE = PROJECT / PREFIX.rstrip(".").replace(".", "/")
URL = "https://github.com/godelclaw/MeTTapedia/commit/"
BASE = "5fbee2b13a012e03dbce62ffb8ceaae6c3f3602c"
LAST = "4bca8e7b05574d3fb28fcb031f94a2173a3587c2"


def require(result, why):
    if not result:
        raise ValueError(why)


def read(path):
    return path.read_text(encoding="utf-8")


def split_names(field):
    return field.split(",")


def imports(body):
    return re.findall(r"^import\s+(\S+)", body, flags=re.MULTILINE)


def load():
    with (HERE / "milestones.tsv").open(encoding="utf-8", newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    require(len(rows) == 226, "unexpected milestone count")
    manifest = ast.parse(read(ISOLATION / "audit.py"))
    counts = next(ast.literal_eval(stmt.value) for stmt in manifest.body
                  if isinstance(stmt, ast.Assign) and stmt.targets[0].id == "ADDITIONS")
    seen, seen_scripts, declarations = set(), set(), set()
    for i, row in enumerate(rows, 1):
        require(row["id"] == str(i), "out-of-order proof index")
        require(re.fullmatch(r"[a-f0-9]{40}", row["commit"]), "invalid commit")
        row["targets"] = []
        row["exports"] = []
        for audit in split_names(row["audits"]):
            require(re.fullmatch(r"[A-Za-z0-9_]+Audit", audit), audit)
            file = audit + ".lean"
            require(file in counts and file not in seen, file)
            seen.add(file)
            body = read(AUDITS / file)
            names = [s.removeprefix("#print axioms ") for s in body.splitlines()
                     if s.startswith("#print axioms ")]
            require(len(names) == counts[file], file)
            require(not (set(names) & declarations) and len(set(names)) == len(names), file)
            declarations.update(names)
            row["exports"].extend(names)
            row["targets"].extend(imports(body))
        for name in split_names(row["controls"]):
            require(re.fullmatch(r"(?:[a-z0-9_]+/)*[a-z0-9_]+\.py", name), name)
            require((ISOLATION / name).is_file() and name not in seen_scripts, name)
            seen_scripts.add(name)
    require(seen == set(counts) and len(seen) == 229, "unexpected set of audit files")
    require(len(declarations) == 6401, "unexpected number of declarations")
    require(len(seen_scripts) == 226, "unexpected number of control files")
    require(len(set(row["commit"] for row in rows)) == len(rows), "duplicate commit")
    return rows, len(declarations)


def index(rows):
    owners, graph = {}, {}
    for row in rows:
        for stem in split_names(row["modules"]):
            require(re.fullmatch(r"[A-Za-z0-9_]+", stem), stem)
        row["modules"] = [PREFIX + name for name in split_names(row["modules"])]
        for name in row["modules"]:
            require(name not in owners, name)
            owners[name] = row["id"]
            graph[name] = imports(read(SOURCE / (name.removeprefix(PREFIX) + ".lean")))
    require(len(graph) == 1661, "unexpected module count")
    for row in rows:
        for target in row["targets"]:
            require(target in owners, target)
        row["dependencies"] = {
            owners[dep] for name in row["modules"] for dep in graph[name]
            if dep in owners and owners[dep] != row["id"]
        }
        seen, todo = set(), row["targets"].copy()
        while todo:
            name = todo.pop()
            if name in seen:
                continue
            seen.add(name)
            todo.extend(graph.get(name, []))
        missing = set(row["modules"]) - seen
        require(not missing, f"unreachable from audit imports {sorted(missing)}")
    return graph


def ranges(ids):
    spans = []
    for value in ids:
        if spans and spans[-1][1] + 1 == value:
            spans[-1][1] = value
        else:
            spans.append([value, value])
    return ", ".join(str(a) if a == b else f"{a}–{b}" for a, b in spans)


def topics(rows):
    groups = {}
    for row in rows:
        directories = {Path(c).parent for c in split_names(row["controls"])}
        require(len(directories) == 1, row["id"])
        groups.setdefault(directories.pop(), []).append(row)
    print("# Reading paths through the proofs")
    print()
    print("[Guide](../README.md) · [Verification](../verification/README.md) · "
          "[Research commits](../milestones.tsv)")
    print()
    print("Topics follow the locations of the finite controls. "
          "Each milestone appears once. Modules are counted where they first appear, "
          "checks where the declaration is named in an audit. "
          "A topic can depend on results introduced elsewhere.")
    print()
    print("From the results directory, run `python3 -B index.py 26` for the one-percent "
          "proof, or replace 26 with any milestone below. "
          "Run `python3 -B index.py --topics` to reproduce this page.")
    print()
    print("| Topic | Milestones | Modules | Checks |")
    print("|---|---|---:|---:|")
    for folder, entries in groups.items():
        doc = folder / "README.md"
        title = read(ISOLATION / doc).splitlines()[0]
        require(title.startswith("# ") and "|" not in title, title)
        ids = ranges(int(row["id"]) for row in entries)
        mods = sum(len(r["modules"]) for r in entries)
        checks = sum(len(r["exports"]) for r in entries)
        print(f"| [{title[2:]}](../../{doc.as_posix()}) | {ids} | {mods:,} | {checks:,} |")
    totals = [sum(len(r[field]) for r in rows) for field in ("modules", "exports")]
    print(f"| **{len(groups)} topics** | **{len(rows)} milestones** | **{totals[0]:,}** | **{totals[1]:,}** |")


def history(rows):
    """Match the first introduction of every indexed source to Git."""
    interval = BASE + ".." + LAST
    records = subprocess.check_output(
        ["git", "log", "--reverse", "--no-merges", "--no-renames", "--diff-filter=A",
         "--format=!%H%x09%s", "--name-only", interval, "--",
         SOURCE.relative_to(ROOT), AUDITS.relative_to(ROOT)], cwd=ROOT, text=True, encoding="utf-8")
    commits = []
    for line in records.splitlines():
        if line.startswith("!"):
            sha, title = line[1:].split("\t", 1)
            commits.append((sha, title, set()))
        elif line:
            path = ROOT / line
            if (path.parent == SOURCE and path.suffix == ".lean"
                    or path.parent == AUDITS and path.name.endswith("Audit.lean")
                    or ISOLATION in path.parents and path.suffix == ".py"
                    and path != ISOLATION / "audit.py"):
                commits[-1][2].add(path)
    require(len(commits) == len(rows), "historical range incomplete or changed")
    for row, (sha, title, files) in zip(rows, commits):
        require((sha, title) == (row["commit"], row["title"]), row["id"])
        expected = {SOURCE / (name.removeprefix(PREFIX) + ".lean") for name in row["modules"]}
        expected.update(AUDITS / (a + ".lean") for a in split_names(row["audits"]))
        expected.update(ISOLATION / x for x in split_names(row["controls"]))
        require(files == expected, f"wrong source list for {sha}")
    print(f"Matched {len(rows)} commits and their original module, audit and control lists.")


def commands(row):
    print("lake build", *row["targets"])
    replay = AUDITS.relative_to(ROOT) / "replay.py"
    print("lake env python3 -B", "../../" + str(replay), *split_names(row["audits"]))
    for name in split_names(row["controls"]):
        print("python3 -B", "../../" + str(ISOLATION.relative_to(ROOT) / name))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("query", nargs="?", help="ordinal or substring of a title, module or declaration")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--commands", action="store_true", help="print shell commands from lean/mettapedia")
    mode.add_argument("--exports", action="store_true", help="list audited declarations")
    mode.add_argument("--graph", action="store_true", help="print direct module import edges as TSV")
    mode.add_argument("--controls", action="store_true", help="execute the selected Python checks")
    mode.add_argument("--targets", action="store_true", help="print the selected Lean build targets")
    mode.add_argument("--topics", action="store_true", help="generate the topic table as Markdown")
    mode.add_argument("--history", action="store_true", help="compare entire index with local Git history")
    args = parser.parse_args()
    rows, results = load()
    graph = index(rows)
    if args.topics:
        if args.query:
            parser.error("--topics takes no query")
        topics(rows)
        return
    if args.history:
        if args.query:
            parser.error("--history checks the whole index")
        history(rows)
        return
    if not args.query and not any((args.commands, args.exports, args.graph, args.controls, args.targets)):
        print(f"{len(rows)} milestones, {results} declaration checks, {len(graph)} indexed witness modules")
        print("Use an ordinal or search phrase, or --help for output options.")
        return
    selected = 0
    targets = set()
    for row in rows:
        if args.query:
            if args.query.isdecimal():
                if row["id"] != args.query:
                    continue
            elif args.query.casefold() not in " ".join(
                    [row["title"], row["audits"], row["commit"], *row["targets"],
                     *row["exports"], *row["modules"]]).casefold():
                continue
        selected += 1
        if args.targets:
            targets.update(row["targets"])
        elif args.commands:
            commands(row)
        elif args.exports:
            for name in row["exports"]:
                print(row["id"], name, sep="\t")
        elif args.graph:
            for name in row["modules"]:
                for dep in graph[name]:
                    print(row["id"], name, dep, sep="\t")
        elif args.controls:
            for name in split_names(row["controls"]):
                print(row["id"], name, flush=True)
                subprocess.run([sys.executable, "-B", str(ISOLATION / name)], cwd=ROOT, check=True)
        else:
            print(row["id"], row["title"])
            print(URL + row["commit"])
            print("Other groups imported in this revision", *sorted(row["dependencies"], key=int))
            commands(row)
    if args.targets and selected:
        print(*sorted(targets))
    if not selected:
        parser.error("no matching entry")


if __name__ == "__main__":
    main()
