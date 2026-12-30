"""Audit one shared repair with a sparse naming map and reusable edge laws."""

import argparse
import json
from pathlib import Path
import re
import runpy
import subprocess as sp
import tempfile

from check_intern import HERE, TRIANGLE, check, digest, require
from check_join import EXPECTED, check_uses, module, parent

CHART = json.loads((HERE / "chart.json").read_text())


def one_direction():
    """Only the derivation of the final geometric guard changes."""
    return dict(CHART, module=dict(CHART["module"],
        exported=26292221, bytes=362867190,
        proof_sha256="f87ae2595c89dda647aaafca505c422ffb53bca721b5e3f1f57d61667ffa0f00"),
        laws={**CHART["laws"], "triangle-stock-guard": 26291706})


def totals(log, record, count):
    stats = record["stats"]
    require([json.loads(s) for s in log if s.startswith('{"input_steps"')] == [stats], "pass")
    require(stats["input_steps"] == count, "size of input")
    require(stats["output_steps"] == sum(stats["opcodes"]), "instruction classes")
    return stats["output_steps"]


def trace_join(tmp, stock, producer, review, base, log, *, rows=None, other=(), chart=CHART):
    """Locate the original equations in the two modules, before row relocation."""
    scan = tmp / "scan"
    sp.run(["c++", "-std=c++17", "-O3", HERE.parent / "embedded/urban_scan.cpp",
            "-o", scan], check=True)
    child = review / "module2"
    module(child, "cf027", chart["module"])
    module(base, "cf035")
    co = TRIANGLE / "stock"
    known = {}
    for folder in (TRIANGLE, co):
        known.update(json.loads((folder / "receipt.json").read_text())["fresh"])
    locate = runpy.run_path(str(co / "check_use.py"))["locate"]
    laws = locate(tmp, stock, producer, child, known)
    require(laws == chart["laws"], "triangle laws")
    six = review / "control6/proof.umd"
    require(digest(six)[0] == EXPECTED["six_challenge_sha256"], "scan definitions")
    shared, a, b, c, first, second = rows or chart["passes"][0]["trace"]
    trace = [f"input row {r} pruned" for r in EXPECTED["pruned_host_guard_rows"]]
    for name, folder, end in (("cf027", child, first), ("cf035", base, second)):
        key = EXPECTED["modules"][name]
        cut, guard = key["cut"], key["stock_guard_row"]
        with (folder / "proof.ump").open("rb") as f:
            found = sp.check_output([scan, six, folder / "challenge.umd", "96672"],
                                    stdin=f, text=True)
        require(found.split()[-2:] == ["proof", str(guard)], f"{name} repair")
        trace += [f"cut {cut} row {guard} becomes row {shared}", f"cut {cut} becomes row {end}"]
    cut = EXPECTED["modules"]["cf027"]["cut"]
    trace.append(f"cut {cut} row {laws['triangle-stock-graphs']} pruned")
    for law, row in zip(("diagram-triangle-repair", "diagram-triangle-guard", "triangle-stock-guard"),
                        (a, b, c), strict=True):
        trace.append(f"cut {cut} row {laws[law]} becomes row {row}")
    trace.extend(other)
    require(sorted(trace) == sorted(s for s in log if s.startswith(("cut ", "input row "))),
            "trace of substitutions")


def trace_passes(join, logs, axis=None, *, receipt=CHART, prefix="joint"):
    initial, *passes = receipt["passes"]
    if axis:
        passes[-1] = axis["pass"]
    count = totals(join, initial, EXPECTED["statistics"]["input_steps"])
    before = initial["trace"]
    for i, record in enumerate(passes, 1):
        if "schedule" in record:
            sched = record["schedule"]
            stage = (logs / f"{prefix}{i}.schedule").read_text().splitlines()
            report = [s for s in stage if " input," in s][-1]
            keys = ("input", "out", "hits", "trials", "replaced", "moved", "limited")
            require([int(x) for x in re.findall(r"\d+", report)] == [sched[k] for k in keys],
                    "schedule")
            require(count == sched["input"] == sched["out"] + sched["replaced"], "definitions")
            count = sched["out"]
            shift = sorted(zip(before, record["scheduled"], strict=True))
            require([s for s in stage if s.startswith("row ")] ==
                    [f"row {a} -> {b}" for a, b in shift], "scheduled trace")
            before = record["scheduled"]
        log = (logs / f"{prefix}{i}.compose").read_text().splitlines()
        if axis and record is passes[-1]:
            require([s for s in log if s.startswith("axis ")] ==
                    ["axis " + " ".join(map(str, axis["attempts"]))], "axis applications")
        count = totals(log, record, count)
        shift = sorted(zip(before, record["trace"], strict=True))
        require([s for s in log if s.startswith("input row ")] ==
                [f"input row {a} becomes row {b}" for a, b in shift], "sharing trace")
        before = record["trace"]
    return before


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "review", "parent"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--reverse", action="store_true",
                        help="Derive the second orientation of each retained edge")
    cmd = parser.add_subparsers(dest="cmd", required=True)
    cmd.add_parser("generate")
    verify = cmd.add_parser("verify")
    for name in ("producer", "proof", "logs"):
        verify.add_argument(name, type=Path)
    verify.add_argument("--axis", action="store_true",
                        help="Check the pass using a single projection")
    args = parser.parse_args()
    chart = one_direction() if args.reverse else CHART
    stock = args.stock.resolve()
    rev = sp.check_output(["git", "-C", stock, "rev-parse", "HEAD"], text=True).strip()
    require(rev == EXPECTED["stock_revision"], "stock revision")
    sp.run(["git", "-C", stock, "diff", "--exit-code", "HEAD", "--"], check=True)
    require(chart["module"]["challenge_sha256"] ==
            EXPECTED["modules"]["cf027"]["challenge_sha256"], "unchanged child challenge")
    if args.cmd == "generate":
        parent(stock, args.review / "module2", args.parent, chart["module"])
        return
    spec = stock / "definitions/four-color/www/challenge.umd"
    require(digest(spec)[0] == EXPECTED["challenge_sha256"], "challenge")
    axis = json.loads((HERE / "axis.json").read_text()) if args.axis else None
    if args.reverse:
        chart = {**chart, **json.loads((HERE / "single.json").read_text())}
        axis = {"attempts": chart["attempts"], "pass": chart["passes"][-1]}
    final = axis["pass"] if axis else chart["passes"][-1]
    require(digest(args.proof) == ((chart if args.reverse else axis or chart)["sha256"], final["stats"]["output_bytes"]),
            "proof")
    join = (args.logs / "chart.join").read_text().splitlines()
    with tempfile.TemporaryDirectory() as d:
        tmp = Path(d)
        trace_join(tmp, stock, args.producer.resolve(), args.review, args.parent, join, chart=chart)
        rows = trace_passes(join, args.logs, axis, receipt=chart)
        reaches = tmp / "reaches"
        sp.run(["c++", "-std=c++17", "-O3", HERE / "reaches.cpp", "-o", reaches], check=True)
        check_uses(reaches, args.proof, *rows)
        challenge = spec.read_bytes()
        check(stock, tmp, challenge, args.proof, True)
        mutation = runpy.run_path(str(TRIANGLE / "replay.py"))["negative"](challenge)
        check(stock, tmp, mutation, args.proof, False)


if __name__ == "__main__":
    main()
