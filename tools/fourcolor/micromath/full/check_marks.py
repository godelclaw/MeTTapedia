"""Audit four consumed exclusions, two distinct inputs and one triangle theorem."""
import argparse
import json
from pathlib import Path
import runpy
import struct
import subprocess as sp
import tempfile

from check_chart import CHART, one_direction, trace_join, trace_passes
from check_intern import HERE, TRIANGLE, check, digest, opened, require
from check_join import EXPECTED, module
from marks import CHILD, PARENT, child_proof, in_host


def parent_slice(tmp, stock, work, host):
    """Check the host expansion before tracking a use of cf293."""
    parent = work / "parent.umd"
    proof = work / "p293.ump"
    require(digest(parent)[0] == PARENT, "original three-mark goal")
    data = (work / "p293.umd").read_bytes()
    require(data == in_host(parent.read_bytes(), host), "expansion")
    require(digest(proof)[0] ==
            "148c5cd7027fe0ae040333295608ea32e5a802b72b2c6bee115bace387333f51",
            "host slice")
    check(stock, tmp, data, proof, True)
    pos = 24 + struct.unpack_from("<Q", data, 16)[0] * 32
    changed = data[:pos - 24] + struct.pack("<3Q", 3, 7, 7) + data[pos:]
    check(stock, tmp, changed, proof, False)
    return proof


def marked_rows(tmp, stock, producer, work, host, reverse, transfer, guard, shared, large,
                chart, small):
    """Match both occurrences of the three-mark predicate using a stock dictionary."""
    child = work / "module2"
    module(child, "cf269", {
        "challenge_sha256": CHILD,
        "proof_sha256": child_proof(reverse),
    })
    proof = parent_slice(tmp, stock, work, host)
    dictionary = work / "dictionary/proof.umd"
    require(digest(dictionary)[0] ==
            "001c1238d5bf7ec31a18019c968b0dcf64d8b447c838d351bf70982a10d8c4aa",
            "stock syntax dictionary")
    scan = tmp / "scan"
    sp.run(["c++", "-std=c++17", "-O3", HERE.parent / "embedded/urban_scan.cpp",
            "-o", scan], check=True)
    for symbol, source, statement, target in [
        ("358106", proof, work / "p293.umd", 20179868),
        ("358106", child / "proof.ump", child / "challenge.umd", 36350393),
    ]:
        with source.open("rb") as f:
            found = sp.check_output([scan, dictionary, statement, symbol], stdin=f, text=True)
        require(found.split()[-2:] == ["proof", str(target)], "three-mark repair")

    locate = runpy.run_path(str(TRIANGLE / "stock/check_use.py"))["locate"]
    known = json.loads((TRIANGLE / "receipt.json").read_text())["fresh"]
    for law, checksum in (
        ("triangle-stock-graphs",
         "add50b7d38658e42cd5595f244cf59b08df2ec82f85e501c43b7cf76587a0b55"),
        ("triangle-stock-guard",
         "87a4babd51ceda8bf02127cad502416e2f8e35e323ba9041f737a2c0032c8000"),
    ):
        known[law] = {"challenge_sha256": checksum}
    laws = locate(tmp, stock, producer, child, known)
    last = 38316058 if reverse else 38398112
    require(laws == {
        "triangle-stock-graphs": 37284356,
        "diagram-triangle-repair": 37620602,
        "diagram-triangle-guard": 37636451,
        "triangle-stock-guard": last,
    }, "three-mark transfer")
    return [
        "cut 163562151 row 37284356 pruned",
        "input row 163561975 pruned",
        f"cut 163562151 row 37620602 becomes row {transfer}",
        f"cut 163562151 row 37636451 becomes row {guard}",
        f"cut 190453201 row 20179868 becomes row {shared}",
        f"cut 163562151 row 36350393 becomes row {shared}",
        f"input row 190453041 becomes row {shared}",
        f"cut 190453201 becomes row {large}",
        f"cut 163562151 row {last} becomes row {chart}",
        f"cut 163562151 becomes row {small}",
    ]


def second(tmp, stock, producer, work, rows, host, reverse):
    _, transfer, guard, _, _, _, shared, large, chart, small = rows
    host_row = 466459846 if reverse else 466513075
    extra = marked_rows(tmp, stock, producer, work, host, reverse, transfer, guard, shared,
                        large, chart, small)
    return [*extra, f"input row 474058392 becomes row {host_row}"]


def consumers(executable, proof, rows):
    """Trace dependencies of each exclusion, then cut all four at once."""
    first, transfer, guard, old, a, b, second, c, new, d = rows
    deps = {
        first: [], transfer: [], guard: [transfer], old: [transfer, guard],
        a: [first, transfer, guard, old], b: [first],
        second: [], c: [second], new: [transfer, guard],
        d: [transfer, guard, second, new],
    }
    cuts = [a, b, c, d]
    for cut in (False, True):
        flags = [opt for r in cuts for opt in ("--cut", str(r))] if cut else []
        with opened(proof) as stream:
            out = sp.check_output([executable, "--show", *flags, *map(str, rows)],
                                  stdin=stream, text=True)
        uses, live = [], []
        for r, prev in deps.items():
            uses.append(" ".join([str(r), "uses",
                                  *map(str, [] if cut and r in cuts else prev)]))
            live.append(f"{r} " + ("unused" if cut and r not in cuts else "reaches"))
        require(out.splitlines() == uses + live, "transfer or exclusion dependencies")
    print("Both marked repairs feed two exclusions. Both pairs use the same triangle law.",
          flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "first", "review", "parent", "second", "work", "logs", "proof"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--reverse", action="store_true",
                        help="Check shared orientation proofs for both pairs")
    args = parser.parse_args()
    stock = args.stock.resolve()
    rev = sp.check_output(["git", "-C", stock, "rev-parse", "HEAD"], text=True).strip()
    require(rev == EXPECTED["stock_revision"], "stock revision")
    sp.run(["git", "-C", stock, "diff", "--exit-code", "HEAD", "--"], check=True)
    spec = stock / "definitions/four-color/www/challenge.umd"
    require(digest(spec)[0] == EXPECTED["challenge_sha256"], "challenge")
    challenge = spec.read_bytes()
    name = "reverse.json" if args.reverse else "marks.json"
    receipt = json.loads((HERE / name).read_text())
    require(digest(args.proof) == (receipt["sha256"],
                                   receipt["passes"][-1]["stats"]["output_bytes"]), "proof")
    join = (args.logs / "combined.join").read_text().splitlines()
    initial = receipt["passes"][0]["trace"]
    with tempfile.TemporaryDirectory() as d:
        other = second(Path(d), stock, args.second.resolve(), args.work, initial,
                       challenge, args.reverse)
    with tempfile.TemporaryDirectory() as d:
        tmp = Path(d)
        trace_join(tmp, stock, args.first.resolve(), args.review, args.parent, join,
                   rows=initial[:6], other=other, chart=one_direction() if args.reverse else CHART)
        axis = {"attempts": receipt["attempts"], "pass": receipt["passes"][-1]}
        rows = trace_passes(join, args.logs, axis, receipt=receipt, prefix="comb")
        reaches = tmp / "reaches"
        sp.run(["c++", "-std=c++17", "-O3", HERE / "reaches.cpp", "-o", reaches], check=True)
        consumers(reaches, args.proof, rows)
        check(stock, tmp, challenge, args.proof, True)
        mutation = runpy.run_path(str(TRIANGLE / "replay.py"))["negative"](challenge)
        check(stock, tmp, mutation, args.proof, False)


if __name__ == "__main__":
    main()
