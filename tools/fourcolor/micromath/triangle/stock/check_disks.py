"""Reproduce the stock marked-triangle deduction and its exclusion consumers."""

import argparse
import json
import os
import runpy
import struct
import subprocess as sp
import sys
import tempfile
from pathlib import Path
from types import SimpleNamespace

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "embedded"))
from hinge_disks import read

replay = SimpleNamespace(**runpy.run_path(str(HERE.parent / "replay.py")))
check, digest, need = replay.check, replay.digest, replay.need

LAWS = tuple(
    "triangle-stock-" + name for name in ("rings", "interiors", "graphs", "guard")
)
SIX = ("cf015", "cf040", "cf035", "cf011", "cf029", "cf027")
PAIR = ("cf035", "cf027")
# The stock snapshots use distinct local symbol numbers. Compare the root
# expressions by expanding definitions, fixing the primitive symbols.
EXPECTED = {
    2: "3805dbe7f2fbeba050675542c822a26799cde706998103c8f956c9043859e17e",
    6: "36f267cf2fed7698c306c5ff95ebd486761803b19cbeabf353aa26577080ae6f",
}
MODULE = "bc1628030f37ce5d114832976023ca2e436080ecfc78b296c9c7e01fc1605fce"


def expression(data):
    last, count = struct.unpack_from("<2Q", data, 8)
    pos = 24 + count * 32
    need(
        data[:8] == b"MiMATH\0\4"
        and struct.unpack_from("<3Q", data, pos) == (8, 7, last),
        "challenge root",
    )
    defs = {}
    for o, f, x, y in struct.iter_unpack("<4Q", data[24:pos]):
        if o > max(f, x, y):
            defs.setdefault(o, (f, x, y))
    seen = {}

    def visit(v):
        if v not in seen:
            if v in defs:
                term = b"".join(visit(i) for i in defs[v])
            else:
                need(
                    v in (0, 1, 2, 3, 4, 5, 6, 19, 20, 34, 52, 55, 68, 69, 70),
                    "unexpected primitive",
                )
                term = struct.pack("<Q", v)
            seen[v] = bytes.fromhex(digest(term))
        return seen[v]

    return visit(last).hex()


def files(inputs, name):
    dirs = list(inputs.glob("*/" + name))
    need(len(dirs) == 1, "one stock input per disk")
    folder = dirs[0]
    paths = [folder / i for i in ("witness", "diagram", "lrat", "structure")]
    need(
        all(p.is_file() and len(str(p).split()) == 1 for p in paths),
        "batch input files",
    )
    return " ".join(map(str, paths))


def verify_batch(stock, folder, mode, size, rows, *, module_sha=MODULE):
    raw = mode == "module"
    suffix = "challenge.umd" if raw else "proof.umd"
    data = (folder / suffix).read_bytes()
    proof = folder / "proof.ump"
    summary = json.loads((folder / "proof.json").read_text())
    assembly = json.loads((folder / "proof.assembly.json").read_text())
    need(
        summary["graphs"] == rows and assembly["catalog_sources"] == size,
        "compiler and exclusion counts",
    )
    need(
        not summary["admissions"]
        and not assembly["fixed_assumptions"]
        and not (folder / "proof.fixed-assumptions").read_bytes(),
        "admission audit",
    )
    root = expression(data)
    if raw:
        need(digest(data) == module_sha, "changed independent child challenge")
        pos = 24 + struct.unpack_from("<Q", data, 16)[0] * 32
        changed = data[: pos - 24] + struct.pack("<3Q", 3, 7, 7) + data[pos:]
    else:
        need(root == EXPECTED[size], "batch conclusion differs from stock")
        changed = replay.negative(data)
    with tempfile.TemporaryDirectory() as work:
        check(stock, Path(work), data, proof, True)
        check(stock, Path(work), changed, proof, False)
    return {
        "source_disks": rows,
        "conclusions": size,
        "admissions": 0,
        "exported": summary["exported"],
        "bytes": proof.stat().st_size,
        "challenge_sha256": digest(data),
        "root_digest": root,
        "proof_sha256": digest(proof.read_bytes()),
        "both_accepted": True,
        "both_rejected_changed_goal": True,
    }


def batch(stock, prover, inputs, work, child, ids, mode, *, parent="cf035", module_sha=MODULE):
    raw = mode == "module"
    direct = mode != "control"
    rows = ids[:-1] if direct else ids
    folder = work / (mode + str(len(ids)))
    folder.mkdir()
    manifest = folder / "manifest"
    manifest.write_text("".join(files(inputs, name) + "\n" for name in rows))
    exe = Path("build/four-color/flip-certificate")
    cmd = [(prover if direct else stock) / exe, "--batch-exclusions", manifest, "proof"]
    env = {
        k: v
        for k, v in os.environ.items()
        if not k.startswith(("UM4CT_", "MICROMATH_PROOF_"))
    }
    if raw:
        env = runpy.run_path(
            str(stock / "prover/four-color/experiment/bound-options.py")
        )["signed_environment"](env, integrated=True, native_only=True)
        env.update(
            UM4CT_COLLECT_TEMPORARIES="1",
            MICROMATH_PROOF_WINDOW_STEPS="32768",
            MICROMATH_PROOF_WINDOW_FACTS="16384",
        )
        sp.run(
            [stock / exe, "--build-exclusion-challenge", child, "challenge.umd"],
            check=True,
            cwd=folder,
            env=env,
        )
        cmd.extend(
            ["--raw", "--challenge", "challenge.umd", "--exclusion-fixture", child]
        )
    if direct:
        env.update(
            UM4CT_TRIANGLE_STRUCTURE=str(child),
            UM4CT_TRIANGLE_INDEX=str(ids.index(parent)),
        )
    with (folder / "run.log").open("w") as log:
        sp.run(cmd, check=True, cwd=folder, stdout=log, stderr=sp.STDOUT, env=env)
    need(
        ("Boundary subdivision: structure calls" in (folder / "run.log").read_text())
        == direct,
        "transport branch",
    )
    result = verify_batch(stock, folder, mode, 1 if raw else len(ids), len(rows),
                          module_sha=module_sha)
    print(folder.name, result["exported"], flush=True)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ["stock", "producer", "inputs", "work"]:
        parser.add_argument(name, type=Path)
    parser.add_argument(
        "--controls",
        action="store_true",
        help="also compile the independent cf027 proof for comparison",
    )
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    stock, prover, inputs, work = (
        p.resolve() for p in (args.stock, args.producer, args.inputs, args.work)
    )
    need(stock != prover, "keep stock checkers separate")
    work.mkdir()
    with tempfile.TemporaryDirectory() as folder:
        results = replay.replay(stock, prover, Path(folder), LAWS)
    child = work / "structure"
    graphs = read(stock)
    structure = runpy.run_path(
        str(stock / "prover/four-color/experiment/structure-input.py")
    )
    structure["write"](child, structure["witnesses"](graphs[27]))
    for ids in [PAIR, SIX]:
        for mode in ["direct", "control"] if args.controls else ["direct"]:
            results[mode + str(len(ids))] = batch(
                stock, prover, inputs, work, child, ids, mode
            )
    results["module"] = batch(stock, prover, inputs, work, child, PAIR, "module")
    if args.out:
        args.out.write_text(json.dumps(results, indent=2) + "\n")
    else:
        expected = json.loads((HERE / "receipt.json").read_text())
        for key, value in results.items():
            need(expected[key] == value, f"changed result for {key}")


if __name__ == "__main__":
    main()
