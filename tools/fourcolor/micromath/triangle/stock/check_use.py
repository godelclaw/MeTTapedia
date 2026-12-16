"""Trace the checked triangle laws from their independent goals to the final inference."""

import argparse
import hashlib
import json
import re
import runpy
import struct
import subprocess as sp
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
MM = HERE.parents[1]
CUT = 472897855
# Guarded repairs, followed by their two configuration exclusions in Urban's stream.
HOST = (34508380, 36309166, CUT, 472931817)
LAWS = (
    "triangle-stock-graphs",
    "diagram-triangle-repair",
    "diagram-triangle-guard",
    "triangle-stock-guard",
)


def need(test, reason):
    if not test:
        raise ValueError(reason)


def sha(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def query(stream, *cmd):
    with stream.open("rb") as f:
        return sp.check_output(cmd, stdin=f, text=True)


def trace(work, stream, rows, cut=False):
    args = ["--cut", str(CUT)] if cut else []
    output = query(stream, work / "reaches", *args, *map(str, sorted(rows)))
    found = {int(i): state for i, state in map(str.split, output.splitlines())}
    need(set(found) == set(rows), "missing dependency result")
    return found


def locate(work, stock, producer, module, receipt):
    base = work / "base.umd"
    sp.run([stock / "build-axioms", "--fragment", "finitary", base], check=True)
    by_name = {}
    for law in LAWS:
        goal = work / (law + ".umd")
        sp.run(
            [
                producer / "definitions/build-four-color-finitary-challenge",
                law,
                base,
                goal,
            ],
            check=True,
        )
        need(sha(goal) == receipt[law]["challenge_sha256"], f"changed {law}")
        symbol = struct.unpack_from("<Q", goal.read_bytes(), 8)[0]
        answer = query(
            module / "proof.ump",
            work / "scan",
            goal,
            module / "challenge.umd",
            str(symbol),
        )
        match = re.search(
            rf"^{symbol} first \d+ eqn \d+ proof ([1-9]\d*)$", answer, re.MULTILINE
        )
        need(match, f"missing {law}")
        by_name[law] = int(match[1])
    return by_name


def audit(args, work):
    direct = json.loads((HERE / "receipt.json").read_text())
    general = json.loads((HERE.parent / "receipt.json").read_text())
    previous = json.loads((MM / "full/projected.json").read_text())
    for name, path in [
        ("scan", "embedded/urban_scan.cpp"),
        ("reaches", "full/reaches.cpp"),
    ]:
        sp.run(["c++", "-std=c++17", "-O3", MM / path, "-o", work / name], check=True)
    challenge = args.stock / "definitions/four-color/www/challenge.umd"
    need(
        sha(challenge) == previous["challenge_sha256"], "changed Four Colour challenge"
    )
    replay = runpy.run_path(str(HERE.parent / "replay.py"))
    replay["check"](
        args.stock.resolve(),
        work,
        replay["negative"](challenge.read_bytes()),
        args.complete.resolve(),
        False,
    )
    need(sha(args.urban) == previous["input"]["sha256"], "changed Urban stream")
    for kind, file in [("challenge", "challenge.umd"), ("proof", "proof.ump")]:
        need(
            sha(args.module / file) == direct["module"][kind + "_sha256"],
            f"changed module {kind}",
        )
    laws = locate(
        work, args.stock, args.producer, args.module, general["fresh"] | direct["fresh"]
    )
    live = trace(work, args.module / "proof.ump", laws.values())
    need(all(s == "reaches" for s in live.values()), "dead law in module")
    log = args.log.read_text()
    pairs = re.findall(r"^module row (\d+) becomes row (\d+)$", log, re.MULTILINE)
    rows = {int(old): int(new) for old, new in pairs}
    goal = re.findall(r"^emitted module goal at row (\d+)$", log, re.MULTILINE)
    pruned = re.findall(r"^module row (\d+) pruned$", log, re.MULTILINE)
    decode = "triangle-stock-graphs"
    need(pruned == [str(laws[decode])], "unexpected pruned module rows")
    need(
        len(pairs) == len(rows) and set(rows) == set(laws.values()) - {laws[decode]},
        "row mapping",
    )
    need(
        len(goal) == 1 and f"replaced host row {CUT} by module conclusion " in log,
        "unexpected substitution",
    )
    targets = [*rows.values(), int(goal[0])]
    final = trace(work, args.complete, targets)
    need(all(s == "reaches" for s in final.values()), "dead premise in complete proof")
    original = trace(work, args.urban, HOST)
    changed = trace(work, args.urban, HOST, cut=True)
    need(all(s == "reaches" for s in original.values()), "missing original dependency")
    need(
        [changed[i] for i in HOST] == ["unused", "reaches", "reaches", "reaches"],
        "unexpected alternate path",
    )
    return {
        "complete_sha256": sha(args.complete),
        "both_rejected_false_consequent": True,
        "pruned_after_sharing": {decode: laws[decode]},
        "reaches_final": {
            law: {"module_row": old, "complete_row": rows[old]}
            for law, old in laws.items()
            if old in rows
        },
        "module_goal_row": int(goal[0]),
        "urban_before": original,
        "urban_with_independent_cut": changed,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "producer", "module", "urban", "complete", "log"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        result = audit(args, Path(tmp))
    data = json.dumps(result, indent=2)
    print(data)
    expected = json.loads((HERE / "direct.json").read_text())
    need(json.loads(data) == expected["dependency_audit"], "changed audit or proof")


if __name__ == "__main__":
    main()
