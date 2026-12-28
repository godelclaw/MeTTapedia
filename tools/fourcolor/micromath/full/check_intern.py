"""Replay a shared one-universe Four Colour proof and trace the joint repair.

Inputs may be raw MiPROOF files or Zstandard streams. The two checkers
recognize only ordinary Micromath. Provenance is a separate observation.
"""
import argparse
from contextlib import contextmanager
import hashlib
import json
from pathlib import Path
import re
import runpy
import signal
import subprocess as sp
import tempfile

HERE = Path(__file__).resolve().parent
TRIANGLE = HERE.parent / "triangle"


def require(test, error):
    if not test:
        raise ValueError(error)


@contextmanager
def opened(proof, early=False):
    if proof.suffix != ".zst":
        with proof.open("rb") as f:
            yield f
        return
    with sp.Popen(["zstd", "-qdc", proof], stdout=sp.PIPE) as unzip:
        with unzip.stdout as f:
            yield f
        status = unzip.wait()
        require(status == 0 or early and status == -signal.SIGPIPE, "decompression")


def digest(proof):
    h = hashlib.sha256()
    size = 0
    with opened(proof) as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            size += len(chunk)
            h.update(chunk)
    return h.hexdigest(), size


def check(um, work, data, proof, accept):
    spec = work / "challenge.umd"
    spec.write_bytes(data)
    for command in (
        [um / "check-solution", spec, "-"],
        [um / "build/four-color/independent-check"],
    ):
        with opened(proof, early=not accept) as f:
            result = sp.run(command, cwd=work, stdin=f, capture_output=True)
        if accept:
            ok = result.returncode == 0 and result.stdout.strip() == b"challenge proven"
        else:
            ok = result.returncode == 1 and b"challenge proven" not in result.stdout
        require(ok, f"unexpected verdict from {command[0].name}")
        print(command[0].name, "accepted challenge" if accept else "rejected mutation", flush=True)


def trace(work, proof, log, source, expected):
    receipt = source["dependency_audit"]
    rows = {k: v["complete_row"] for k, v in receipt["reaches_final"].items()}
    rows["exclusion"] = receipt["module_goal_row"]
    pairs = re.findall(r"^input row (\d+) becomes row (\d+)$", log, re.M)
    remap = {int(i): int(j) for i, j in pairs}
    require(len(pairs) == len(rows) and set(remap) == set(rows.values()), "source rows")
    require({k: remap[i] for k, i in rows.items()} == expected, "image rows")
    scan = work / "reaches"
    sp.run(["c++", "-std=c++17", "-O3", HERE / "reaches.cpp", "-o", scan], check=True)
    for cut in (False, True):
        targets = sorted(expected.values())
        goal = expected["exclusion"]
        args = ["--cut", str(goal)] if cut else []
        with opened(proof) as f:
            out = sp.check_output([scan, *args, *map(str, targets)], stdin=f, text=True)
        lines = [f"{i} " + ("unused" if cut and i != goal else "reaches") for i in targets]
        require(out.splitlines() == lines, "unexpected equation dependency")
    print("All tracked laws reach the root through the exclusion.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("kind", choices=("direct", "control"))
    parser.add_argument("proof", type=Path)
    parser.add_argument("log", type=Path)
    args = parser.parse_args()
    stock = args.stock.resolve()
    source = json.loads((TRIANGLE / "stock/direct.json").read_text())
    expected = json.loads((HERE / "intern.json").read_text())[args.kind]
    challenge = stock / "definitions/four-color/www/challenge.umd"
    revision = sp.check_output(["git", "-C", stock, "rev-parse", "HEAD"], text=True).strip()
    require(revision == source["stock_revision"], "stock revision")
    sp.run(["git", "-C", stock, "diff", "--exit-code", "HEAD", "--"], check=True)
    require(digest(challenge)[0] == source["challenge_sha256"], "challenge")
    require(digest(args.proof) == (expected["sha256"], expected["statistics"]["output_bytes"]), "proof")
    log = args.log.read_text()
    stats = [json.loads(s) for s in log.splitlines() if s.startswith('{"input_steps"')]
    require(stats == [expected["statistics"]], "statistics")
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        spec = challenge.read_bytes()
        check(stock, work, spec, args.proof, True)
        mutation = runpy.run_path(str(TRIANGLE / "replay.py"))["negative"](spec)
        check(stock, work, mutation, args.proof, False)
        if args.kind == "direct":
            trace(work, args.proof, log, source, expected["reaches_via_exclusion"])


if __name__ == "__main__":
    main()
