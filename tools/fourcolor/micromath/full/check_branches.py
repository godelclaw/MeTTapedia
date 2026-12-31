"""Track shared repairs and compare the same-order separate repairs in the complete proof."""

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
from check_marks import marked_rows, parent_slice
from marks import CHILD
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


def separate_rows(log, rows, extra=()):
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
    require(sorted(actual) == sorted([*expected, *extra]), "separate repairs")


def join_rows(log, rows, extra=()):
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
    require(sorted(actual) == sorted([*expected, *extra]), "joined proofs and removed guards")


def consumers(reaches, proof, rows, separate, five=False, seven=False):
    prefix = 6 if separate else 8
    base = rows[:prefix]
    if separate:
        common, parent, a, left, b, right = base
        dependencies = {common: [], parent: [common], a: [], left: [a], b: [], right: [b]}
    else:
        common, parent, transfer, guard, first, left, second, right = base
        dependencies = {
            common: [], parent: [common], transfer: [], guard: [transfer],
            first: [transfer, guard], left: [common, transfer, guard, first],
            second: [transfer, guard], right: [common, transfer, guard, second],
        }
    cuts = [parent, left, right]
    for start in range(prefix, len(rows), 4):
        shared, large, chart, small = rows[start:start+4]
        dependencies.update({shared: [], large: [shared]})
        if separate:
            dependencies.update({chart: [], small: [chart]})
        else:
            dependencies.update({chart: [transfer, guard], small: [transfer, guard, shared, chart]})
        cuts.extend((large, small))
    require(len(dependencies) == len(rows) and list(dependencies) == sorted(rows),
            "distinct tracked rows in order")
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
    if seven:
        print("Seven exclusions, seven repairs." if separate else
              "Seven exclusions, three repairs, one shared transfer.", flush=True)
        return
    if five:
        print("Five exclusions, five repairs." if separate else
              "Five exclusions, two repairs, one shared transfer.", flush=True)
        return
    if separate:
        print("Three exclusions use separate repairs.", flush=True)
        return
    print("One repair feeds three exclusions. Both children use the same transfer.", flush=True)


def extension(tmp, stock, host, producer, work, logs, rows, separate):
    """Follow cf293 and cf269 through the same join, or verify separate original slices."""
    shared, large, chart, small = rows[-4:]
    if not separate:
        transfer, guard = rows[2:4]
        return marked_rows(tmp, stock, producer, work, host, True, transfer, guard, shared,
                           large, chart, small)
    parent_slice(tmp, stock, work, host)
    goal = work / "module2/challenge.umd"
    require(digest(goal)[0] == CHILD, "cf269 exclusion")
    data = (logs / "p269.umd").read_bytes()
    require(data == in_host(goal.read_bytes(), host), "cf269 expansion")
    proof = logs / "p269.ump"
    require(digest(proof)[0] ==
            "2415fd1e3f77ce961466af14aa029a622f7cde5c3308855abf9ba844c65436bd",
            "cf269 stock slice")
    check(stock, tmp, data, proof, True)
    return [f"cut 190453201 row 20179868 becomes row {shared}",
            f"input row 190453041 becomes row {shared}",
            f"cut 190453201 becomes row {large}",
            f"input row 163561975 becomes row {chart}",
            f"cut 163562151 becomes row {small}"]


def pair_rows(tmp, stock, host, folder, rows, separate):
    """Match the third parent repair and the fourth use of the transfer."""
    shared, large, chart, small = rows[-4:]
    geom = folder / "proof"

    def expanded(i, checksum):
        data = (geom / f"p{i}.umd").read_bytes()
        original = geom / f"{i}.umd"
        require(digest(original)[0] == GOALS[i], f"original cf{i} goal")
        require(data == in_host(original.read_bytes(), host), f"expanded cf{i} goal")
        proof = geom / f"p{i}.ump"
        require(digest(proof)[0] == checksum, f"original cf{i} slice")
        check(stock, tmp, data, proof, True)
        return proof

    parent = expanded(281, "706c7364c54930eeaa083bfd29b8f16f3ecf1304846653874c2fb8bfac717de2")
    expect = [
        f"input row 172406106 becomes row {shared}",
        f"cut 172406256 becomes row {large}",
        f"cut 151968618 becomes row {small}",
    ]
    if separate:
        expanded(252, "b845f3a55eba45f983b430612ab03b4fbaaef200e362cb39a5dcbd043c2a6d59")
        return [*expect, f"cut 172406256 row 20894755 becomes row {large}",
                f"input row 151968441 becomes row {chart}"]

    transfer, guard = rows[2:4]
    work = folder / "module/module2"
    module(work, "cf252", {"challenge_sha256": GOALS[252], "proof_sha256": PROOFS[252]})
    dictionary = folder / "dictionary/proof.umd"
    require(digest(dictionary)[0] ==
            "4e358dd978c4aa7436ac835e3884e13bb613c786dae2590d77dbff4dcb6031c3",
            "cf281 symbol dictionary")
    scan = tmp / "scan"
    sp.run(["c++", "-std=c++17", "-O3", HERE.parent / "embedded/urban_scan.cpp",
            "-o", scan], check=True)
    for proof, spec, pos in ((parent, geom / "p281.umd", 20894605),
                             (work / "proof.ump", work / "challenge.umd", 35091068)):
        with proof.open("rb") as f:
            found = sp.check_output([scan, dictionary, spec, "289630"], stdin=f, text=True)
        require(found.split()[-2:] == ["proof", str(pos)], "same cf281 repair")
    locate = runpy.run_path(str(TRIANGLE / "stock/check_use.py"))["locate"]
    known = json.loads((TRIANGLE / "receipt.json").read_text())["fresh"]
    for law, checksum in (
        ("triangle-stock-graphs",
         "8eaf90bb86263d94b0fb836db5c1a796429b0f0a95c84fa1b5986867adc4ec57"),
        ("triangle-stock-guard",
         "af565ac9dc1d739a698bfaa4c00ebded1f352d57f3d0fb98a74267b4265f0426"),
    ):
        known[law] = {"challenge_sha256": checksum}
    laws = locate(tmp, stock, folder / "um", work, known)
    require(laws == {
        "triangle-stock-graphs": 36013068,
        "diagram-triangle-repair": 36349490,
        "diagram-triangle-guard": 36365285,
        "triangle-stock-guard": 37140446,
    }, "cf281 to cf252")
    return [*expect, "cut 151968618 row 36013068 pruned", "input row 151968441 pruned",
            f"cut 172406256 row 20894755 becomes row {large}",
            f"cut 151968618 row 35091068 becomes row {shared}",
            f"cut 151968618 row 36349490 becomes row {transfer}",
            f"cut 151968618 row 36365285 becomes row {guard}",
            f"cut 151968618 row 37140446 becomes row {chart}"]


def main():
    parser = ArgumentParser(description=__doc__)
    for name in ("stock", "folder", "logs", "proof"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--separate", action="store_true", help="Check the same-order control")
    parser.add_argument("--five", type=Path, nargs=2, metavar=("PRODUCER", "MARKED"),
                        help="Also include cf293 and cf269 using the reverse orientation law")
    parser.add_argument("--seven", type=Path, metavar="PAIR",
                        help="With --five, also use cf281 and cf252")
    args = parser.parse_args()
    require(not args.seven or args.five, "--seven needs --five")
    stock = args.stock.resolve()
    stem = "seven" if args.seven else "five" if args.five else "branches"
    record = stem + ("_separate.json" if args.separate else ".json")
    receipt = json.loads(Path(__file__).with_name(record).read_text())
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
    initial = receipt["passes"][0]["trace"]
    more = []
    if args.seven:
        with TemporaryDirectory() as d:
            more = pair_rows(Path(d), stock, challenge, args.seven.resolve(), initial, args.separate)
        initial = initial[:-4]
    if args.five:
        producer, work = (p.resolve() for p in args.five)
        with TemporaryDirectory() as d:
            extra = extension(Path(d), stock, challenge, producer, work, args.logs.resolve(),
                              initial, args.separate)
        trace(join, initial[:-4], [*extra, *more])
    else:
        trace(join, initial)
    axis = {"attempts": receipt["attempts"], "pass": last}
    rows = trace_passes(join, args.logs, axis, receipt=receipt, prefix="comb")
    with TemporaryDirectory() as d:
        tmp = Path(d)
        identify(tmp, stock, args.folder.resolve(), challenge, args.separate)
        reaches = tmp / "reaches"
        sp.run(["c++", "-std=c++17", "-O3", HERE / "reaches.cpp", "-o", reaches], check=True)
        consumers(reaches, args.proof, rows, args.separate, bool(args.five), bool(args.seven))
        check(stock, tmp, challenge, args.proof, True)
        mutation = runpy.run_path(str(TRIANGLE / "replay.py"))["negative"](challenge)
        check(stock, tmp, mutation, args.proof, False)


if __name__ == "__main__":
    main()
