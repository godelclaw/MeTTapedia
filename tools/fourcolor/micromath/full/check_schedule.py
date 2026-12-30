"""Verify a scheduled Four Colour stream, optional provenance logs and the two uses."""
import argparse
import json
from pathlib import Path
import re
import runpy
import subprocess as sp
import tempfile

from check_intern import HERE, TRIANGLE, check, digest, require
from check_join import check_uses

DATA = json.loads((HERE / "schedule.json").read_text())


def audit(kind, files):
    if kind == "joint":
        start = json.loads((HERE / "join.json").read_text())
        rows = [start["stock_guard"], *sorted(start["derived"].values()),
                *(start["modules"][f]["exclusion"] for f in ("cf027", "cf035"))]
    else:
        start = json.loads((HERE / "intern.json").read_text())["control"]
        rows = []
    count = start["statistics"]["output_steps"]
    for i, record in enumerate(DATA[kind]):
        sched, summary = record["schedule"], record["statistics"]
        require(sched["input"] == count, "step count before scheduling")
        require(sched["out"] == count - sched["replaced"] == summary["input_steps"],
                "definition count")
        count = summary["output_steps"]
        require(count == sum(summary["opcodes"]), "opcode counts")
        require(rows == record.get("trace_in", []), "cut rows")
        mid, new = record.get("trace_scheduled", []), record.get("trace_out", [])
        require(len(mid) == len(new) == len(rows) and all(mid+new), "trace length")
        if files:
            first, second = [f.read_text().splitlines() for f in files[2*i:2*i+2]]
            movement = [line for line in first if " input," in line]
            report = [int(x) for x in re.findall(r"\d+", movement[-1])]
            require(report == [sched[k] for k in ("input", "out", "hits", "trials",
                                                 "replaced", "moved", "limited")],
                    "scheduling totals")
            require([line for line in first if line.startswith("row ")] ==
                    [f"row {a} -> {b}" for a, b in sorted(zip(rows, mid))], "scheduling trace")
            require([line for line in second if line.startswith("input row ")] ==
                    [f"input row {a} becomes row {b}" for a, b in sorted(zip(mid, new))],
                    "sharing trace")
            require([json.loads(s) for s in second if s.startswith('{"input_steps"')] ==
                    [summary], "sharing totals")
        rows = new
    return rows


def audit_reduction(kind, before, rows, path, commute=False, axis=False):
    record = "axis.json" if axis else "commute.json" if commute else "reduce.json"
    ledger = json.loads((HERE / record).read_text())
    for key in ("stock_revision", "challenge_sha256", "table_exponent"):
        require(ledger[key] == DATA[key], key)
    end = ledger[kind]
    summary = end["statistics"]
    require(before["sha256"] == end["input_sha256"], "reduction input")
    require(before["statistics"]["output_steps"] == summary["input_steps"],
            "reduction input count")
    require(sum(summary["opcodes"]) == summary["output_steps"], "reduction output count")
    new = end.get("trace_out", [])
    require(end.get("trace_in", []) == rows and len(rows) == len(new) and all(new),
            "reduction trace")
    if path:
        log = path.read_text().splitlines()
        if axis:
            require([s for s in log if s.startswith("axis ")] ==
                    ["axis " + " ".join(map(str, end["axis"]))], "axis applications")
        if commute or axis:
            for tag in ("newrev", "flips"):
                require([s for s in log if s.startswith(tag + " ")] ==
                        [f"{tag} {end[tag]}"], f"{tag} count")
            require([s for s in log if s.startswith("unary ")] ==
                    ["unary %d %d" % tuple(end["unary"])], "unary counts")
        require([s for s in log if s.startswith("neutral ")] ==
                [f"neutral {end['neutral']}, unfolded {end['unfolded']}"], "rule counts")
        require([s for s in log if s.startswith("input row ")] ==
                [f"input row {a} becomes row {b}" for a, b in sorted(zip(rows, new))],
                "reduction trace log")
        require([json.loads(s) for s in log if s.startswith('{"input_steps"')] ==
                [summary], "reduction totals")
    return end, new


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("kind", choices=("joint", "control"))
    parser.add_argument("proof", type=Path)
    parser.add_argument("--logs", type=Path, nargs=4,
                        metavar=("SCHEDULE1", "COMPOSE1", "SCHEDULE2", "COMPOSE2"))
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--reduced", action="store_true", help="check the substitution pass")
    mode.add_argument("--commute", action="store_true", help="also move interchanges to shared laws")
    mode.add_argument("--axis", action="store_true", help="use one coordinate (control)")
    parser.add_argument("--reduce-log", type=Path)
    args = parser.parse_args()
    if args.axis and args.kind != "control":
        parser.error("use check_chart.py for the joint proof with --axis")
    if args.reduce_log and not (args.reduced or args.commute or args.axis):
        parser.error("--reduce-log requires --reduced, --commute or --axis")
    stock = args.stock.resolve()
    rev = sp.check_output(["git", "-C", stock, "rev-parse", "HEAD"], text=True).strip()
    require(rev == DATA["stock_revision"], "stock revision")
    sp.run(["git", "-C", stock, "diff", "--exit-code", "HEAD", "--"], check=True)
    spec = stock / "definitions/four-color/www/challenge.umd"
    require(digest(spec)[0] == DATA["challenge_sha256"], "challenge")
    rows = audit(args.kind, args.logs)
    end = DATA[args.kind][-1]
    if args.reduced or args.commute or args.axis:
        end, rows = audit_reduction(args.kind, end, rows, args.reduce_log, args.commute, args.axis)
    require(digest(args.proof) == (end["sha256"], end["statistics"]["output_bytes"]), "proof")
    with tempfile.TemporaryDirectory() as d:
        tmp = Path(d)
        if args.kind == "joint":
            reaches = tmp / "reaches"
            sp.run(["c++", "-std=c++17", "-O3", HERE / "reaches.cpp", "-o", reaches], check=True)
            check_uses(reaches, args.proof, *rows)
        challenge = spec.read_bytes()
        check(stock, tmp, challenge, args.proof, True)
        mutation = runpy.run_path(str(TRIANGLE / "replay.py"))["negative"](challenge)
        check(stock, tmp, mutation, args.proof, False)


if __name__ == "__main__":
    main()
