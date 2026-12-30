"""Reproduce the stock parent and audit both consumers of its proof."""
import argparse
import json
import os
from pathlib import Path
import runpy
import subprocess as sp
import tempfile

from check_intern import HERE, TRIANGLE, check, digest, opened, require

EXPECTED = json.loads((HERE / "join.json").read_text())


def module(folder, name, key=None):
    if key is None:
        key = EXPECTED["modules"][name]
    for part, file in (("challenge", "challenge.umd"), ("proof", "proof.ump")):
        require(digest(folder / file)[0] == key[part + "_sha256"], f"{name} {part}")


def parent(um, child, folder, child_record=None):
    module(child, "cf027", child_record)
    folder.mkdir()
    manifest = (child / "manifest").read_text()
    fields = manifest.split()
    require(len(fields) == 4 and Path(fields[3]).parent.name == "cf035", "stock disk")
    (folder / "manifest").write_text(manifest)
    setup = runpy.run_path(str(um / "prover/four-color/experiment/bound-options.py"))
    env = {k: v for k, v in os.environ.items() if not k.startswith(("UM4CT_", "MICROMATH_PROOF_"))}
    env = setup["signed_environment"](env, integrated=True, native_only=True)
    env.update(UM4CT_COLLECT_TEMPORARIES="1", MICROMATH_PROOF_WINDOW_STEPS="32768",
               MICROMATH_PROOF_WINDOW_FACTS="16384")
    for args in (
        ["--build-exclusion-challenge", fields[3], "challenge.umd"],
        ["--batch-exclusions", "manifest", "proof", "--raw",
         "--challenge", "challenge.umd", "--exclusion-fixture", fields[3]],
    ):
        sp.run([um / "build/four-color/flip-certificate", *args], cwd=folder, env=env, check=True)
    module(folder, "cf035")
    sp.run([um / "check-solution", "challenge.umd", "proof.ump"], cwd=folder, check=True)


def audit(tmp, args):
    child, stock = args.review / "module2", args.parent
    six = args.review / "control6/proof.umd"
    require(digest(six)[0] == EXPECTED["six_challenge_sha256"], "scan definitions")
    scan, reaches = tmp / "scan", tmp / "reaches"
    for src, out in ((HERE.parent / "embedded/urban_scan.cpp", scan), (HERE / "reaches.cpp", reaches)):
        sp.run(["c++", "-std=c++17", "-O3", src, "-o", out], check=True)

    shared = EXPECTED["stock_guard"]
    trace = [f"input row {r} pruned" for r in EXPECTED["pruned_host_guard_rows"]]
    for name, folder in (("cf027", child), ("cf035", stock)):
        module(folder, name)
        rec = EXPECTED["modules"][name]
        with (folder / "proof.ump").open("rb") as f:
            found = sp.check_output([scan, six, folder / "challenge.umd", "96672"], stdin=f, text=True)
        guard, cut = rec["stock_guard_row"], rec["cut"]
        require(found.split()[-2:] == ["proof", str(guard)], f"{name} guarded repair")
        trace.extend([f"cut {cut} row {guard} becomes row {shared}",
                      f"cut {cut} becomes row {rec['exclusion']}"])
    first, second = [EXPECTED["modules"][name]["exclusion"] for name in ("cf027", "cf035")]
    base = json.loads((TRIANGLE / "stock/direct.json").read_text())["dependency_audit"]
    cut = EXPECTED["modules"]["cf027"]["cut"]
    trace.extend(f"cut {cut} row {old} pruned" for old in base["pruned_after_sharing"].values())
    laws = EXPECTED["derived"]
    for law, row in laws.items():
        old = base["reaches_final"][law]["module_row"]
        trace.append(f"cut {cut} row {old} becomes row {row}")
    log = args.log.read_text().splitlines()
    require(sorted(trace) == sorted(s for s in log if s.startswith(("cut ", "input row "))),
            "trace of substitutions")
    stats = [json.loads(s) for s in log if s.startswith('{"input_steps"')]
    require(stats == [EXPECTED["statistics"]], "statistics")

    check_uses(reaches, args.proof, shared, *sorted(laws.values()), first, second)


def check_uses(reaches, proof, shared, a, b, c, first, second):
    """Trace both exclusion proofs, then stop dependency traversal at their roots."""
    deps = {shared: [], a: [], b: [a], c: [a, b], first: [shared, a, b, c], second: [shared]}
    for drop in (False, True):
        opts = ["--cut", str(first), "--cut", str(second)] if drop else []
        with opened(proof) as stream:
            out = sp.check_output([reaches, "--show", *opts, *map(str, deps)], stdin=stream, text=True)
        uses, live = [], []
        for r, prev in deps.items():
            root = r in (first, second)
            uses.append(" ".join([str(r), "uses", *map(str, [] if drop and root else prev)]))
            live.append(f"{r} " + ("unused" if drop and not root else "reaches"))
        require(out.splitlines() == uses + live, "shared premise or reachability")
    print("Both exclusions use the same guarded repair. Both reach the final theorem.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("review", type=Path)
    parser.add_argument("parent", type=Path)
    cmd = parser.add_subparsers(dest="cmd", required=True)
    cmd.add_parser("generate")
    verify = cmd.add_parser("verify")
    verify.add_argument("proof", type=Path)
    verify.add_argument("log", type=Path)
    args = parser.parse_args()
    stock = args.stock.resolve()
    rev = sp.check_output(["git", "-C", stock, "rev-parse", "HEAD"], text=True).strip()
    require(rev == EXPECTED["stock_revision"], "stock revision")
    sp.run(["git", "-C", stock, "diff", "--exit-code", "HEAD", "--"], check=True)
    if args.cmd == "generate":
        parent(stock, args.review / "module2", args.parent)
        return
    spec = stock / "definitions/four-color/www/challenge.umd"
    require(digest(spec)[0] == EXPECTED["challenge_sha256"], "challenge")
    require(digest(args.proof) == (EXPECTED["sha256"], EXPECTED["statistics"]["output_bytes"]), "proof")
    with tempfile.TemporaryDirectory() as d:
        tmp = Path(d)
        audit(tmp, args)
        challenge = spec.read_bytes()
        check(stock, tmp, challenge, args.proof, True)
        mutation = runpy.run_path(str(TRIANGLE / "replay.py"))["negative"](challenge)
        check(stock, tmp, mutation, args.proof, False)


if __name__ == "__main__":
    main()
