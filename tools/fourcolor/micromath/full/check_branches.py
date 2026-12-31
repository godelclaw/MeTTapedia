"""Trace one parent repair through three exclusions in the complete proof."""

from argparse import ArgumentParser
import json
from pathlib import Path
import runpy
import struct
import subprocess as sp
from tempfile import TemporaryDirectory

from branches import CHARTS, GOALS, PARENT, PROOFS
from check_chart import trace_passes
from check_intern import HERE, TRIANGLE, check, digest, opened, require
from check_join import module
from marks import in_host


# In order, the parent repair, graph comparison, general transfer,
# guarded transfer and instantiated comparison.
TRACK = {
    182: [35007357, 35921636, 36257495, 36273279, 36990889],
    192: [34974303, 35892978, 36229284, 36245158, 36977338],
}
CONCRETE = {
    182: ("160d8938fde4ab00b600a832d16a1439afc226d12980e168cd6eb0680401fc0d",
          "75010156ea3fc5b61cf6a788eb83b33dc01040127e690bb5ae50ef0ddab753ef"),
    192: ("e0395044430799a8ca4587dbf035e50deb89a5346b9ad3d968bc6953b1a04bc4",
          "7f64748cf682653c13e256b2a907363971eec4236c9e9d3751057c5b1727a861"),
}


DIRECT = {
    182: "ad753a27b03b0d8ae273439772d33af25783d6176c5344c50ecb7f954501645e",
    192: "968afec8e7345d64c6db4b9a6ecc0e7e5200e9ca1725d1edc0e7fc77d67a7cf4",
}


def identify(tmp, stock, folder, challenge, separate):
    geom = folder / "proof"
    goal = geom / "219.umd"
    require(digest(goal)[0] == GOALS[219], "parent exclusion")
    statement = geom / "p219.umd"
    require(in_host(goal.read_bytes(), challenge) == statement.read_bytes(), "host expansion")
    parent = geom / "p219.ump"
    require(digest(parent)[0] == PARENT, "original exclusion slice")
    data = statement.read_bytes()
    check(stock, tmp, data, parent, True)
    end = 24 + struct.unpack_from("<Q", data, 16)[0] * 32
    altered = data[:end-24] + struct.pack("<3Q", 3, 7, 7) + data[end:]
    check(stock, tmp, altered, parent, False)

    if separate:
        for i, checksum in DIRECT.items():
            goal = geom / f"{i}.umd"
            require(digest(goal)[0] == GOALS[i], "separate exclusion")
            statement = (geom / f"p{i}.umd").read_bytes()
            require(in_host(goal.read_bytes(), challenge) == statement, "host expansion")
            proof = geom / f"p{i}.ump"
            require(digest(proof)[0] == checksum, "stock slice")
            check(stock, tmp, statement, proof, True)
        return

    dictionary = folder / "dictionary/proof.umd"
    require(digest(dictionary)[0] ==
            "79c70461fee9691d12ea331a5b5dfe55e36ed53d9cc36d814be312e9f2546379",
            "guard symbol dictionary")
    scan = tmp / "scan"
    sp.run(["c++", "-std=c++17", "-O3", HERE.parent / "embedded/urban_scan.cpp",
            "-o", scan], check=True)

    def guard(proof, spec, row):
        with proof.open("rb") as f:
            found = sp.check_output([scan, dictionary, spec, "308555"], stdin=f, text=True)
        require(found.split()[-2:] == ["proof", str(row)], "same parent guard")

    guard(parent, statement, 20103825)
    locate = runpy.run_path(str(TRIANGLE / "stock/check_use.py"))["locate"]
    known = json.loads((TRIANGLE / "receipt.json").read_text())["fresh"]
    for i in CHARTS:
        work = folder / str(i) / "module2"
        module(work, f"cf{i}", {"challenge_sha256": GOALS[i], "proof_sha256": PROOFS[i]})
        guard(work / "proof.ump", work / "challenge.umd", TRACK[i][0])
        for law, checksum in zip(("triangle-stock-graphs", "triangle-stock-guard"),
                                 CONCRETE[i], strict=True):
            known[law] = {"challenge_sha256": checksum}
        laws = locate(tmp, stock, folder / f"c{i}", work, known)
        require(laws == dict(zip(("triangle-stock-graphs", "diagram-triangle-repair",
                                   "diagram-triangle-guard", "triangle-stock-guard"),
                                  TRACK[i][1:], strict=True)), "triangle transfer")


def separate_rows(log, rows):
    common, parent, a, left, b, right = rows
    expected = [
        f"input row 130333830 becomes row {common}",
        f"cut 130333982 row 20103825 becomes row {common}",
        f"cut 130333982 becomes row {parent}",
        f"input row 101815907 becomes row {a}",
        f"cut 101816085 becomes row {left}",
        f"input row 110600845 becomes row {b}",
        f"cut 110600995 becomes row {right}",
    ]
    actual = [line for line in log if line.startswith(("input row ", "cut "))]
    require(sorted(actual) == sorted(expected), "separate repairs")


def join_rows(log, rows):
    common, parent, transfer, guard, first, left, second, right = rows
    expected = [
        "input row 101815907 pruned", "input row 110600845 pruned",
        f"input row 130333830 becomes row {common}",
        f"cut 130333982 row 20103825 becomes row {common}",
        f"cut 130333982 becomes row {parent}",
    ]
    for i, cut, chart, child in ((182, 101816085, first, left),
                                 (192, 110600995, second, right)):
        a, b, c, d, e = TRACK[i]
        expected.append(f"cut {cut} row {b} pruned")
        for src, dst in ((a, common), (c, transfer), (d, guard), (e, chart)):
            expected.append(f"cut {cut} row {src} becomes row {dst}")
        expected.append(f"cut {cut} becomes row {child}")
    actual = [line for line in log if line.startswith(("input row ", "cut "))]
    require(sorted(actual) == sorted(expected), "joined proofs and removed guards")


def consumers(reaches, proof, rows, separate):
    if separate:
        common, parent, a, left, b, right = rows
        dependencies = {common: [], parent: [common], a: [], left: [a], b: [], right: [b]}
    else:
        common, parent, transfer, guard, first, left, second, right = rows
        dependencies = {
            common: [], parent: [common], transfer: [], guard: [transfer],
            first: [transfer, guard], left: [common, transfer, guard, first],
            second: [transfer, guard], right: [common, transfer, guard, second],
        }
    cuts = [parent, left, right]
    for cut in (False, True):
        opts = [s for c in cuts for s in ("--cut", str(c))] if cut else []
        with opened(proof) as stream:
            actual = sp.check_output([reaches, "--show", *opts, *map(str, rows)],
                                     stdin=stream, text=True)
        uses, live = [], []
        for r, parents in dependencies.items():
            items = [] if cut and r in cuts else parents
            uses.append(" ".join([str(r), "uses", *map(str, items)]))
            live.append(f"{r} " + ("unused" if cut and r not in cuts else "reaches"))
        require(actual.splitlines() == uses + live, "dependency mismatch")
    if separate:
        print("Three exclusions use separate repairs.", flush=True)
        return
    print("One repair feeds three exclusions. Both children use the same transfer.", flush=True)


def main():
    parser = ArgumentParser(description=__doc__)
    for name in ("stock", "folder", "logs", "proof"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--separate", action="store_true", help="Check the same-order control")
    args = parser.parse_args()
    stock = args.stock.resolve()
    record = "branches_separate.json" if args.separate else "branches.json"
    receipt = json.loads((HERE / record).read_text())
    rev = sp.check_output(["git", "-C", stock, "rev-parse", "HEAD"], text=True).strip()
    require(rev == receipt["stock_revision"], "stock revision")
    sp.run(["git", "-C", stock, "diff", "--exit-code", "HEAD", "--"], check=True)
    spec = stock / "definitions/four-color/www/challenge.umd"
    require(digest(spec)[0] == receipt["challenge_sha256"], "challenge")
    challenge = spec.read_bytes()
    last = receipt["passes"][-1]
    require(digest(args.proof) == (receipt["sha256"], last["stats"]["output_bytes"]), "proof")
    join = (args.logs / "combined.join").read_text().splitlines()
    trace = separate_rows if args.separate else join_rows
    trace(join, receipt["passes"][0]["trace"])
    axis = {"attempts": receipt["attempts"], "pass": last}
    rows = trace_passes(join, args.logs, axis, receipt=receipt, prefix="comb")
    with TemporaryDirectory() as d:
        tmp = Path(d)
        identify(tmp, stock, args.folder.resolve(), challenge, args.separate)
        reaches = tmp / "reaches"
        sp.run(["c++", "-std=c++17", "-O3", HERE / "reaches.cpp", "-o", reaches], check=True)
        consumers(reaches, args.proof, rows, args.separate)
        check(stock, tmp, challenge, args.proof, True)
        mutation = runpy.run_path(str(TRIANGLE / "replay.py"))["negative"](challenge)
        check(stock, tmp, mutation, args.proof, False)


if __name__ == "__main__":
    main()
