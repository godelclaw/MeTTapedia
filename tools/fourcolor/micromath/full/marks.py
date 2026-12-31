"""Prepare the second marked triangle by reusing the three-mark guard of cf293.

Only the untrusted generator changes. Both the four-colour challenge and the
equations at the two cuts belong to the unmodified host proof.
"""
import argparse
import importlib.util
import os
from pathlib import Path
import runpy
import struct
import subprocess as sp
import sys
import tempfile

from check_intern import HERE, TRIANGLE, digest, require

sys.path.insert(0, str(TRIANGLE / "stock"))
from check_disks import batch
from disk_terms import Terms
from hinge_disks import align


CHART = (269, 293, (9, 10, 3), 14,
         [*range(10), 12, 10, 11, 13, *range(15, 23)])
MARKS = ((2, 3), (2, 8), (1, 2))
INDICES = {269: [27, 28, 34], 293: [28, 29, 35]}
CHILD = "18656edaa91055278f824422219c9802f7683959de65af7324a3a815dcb618ca"
PARENT = "52b1077e3cb2d2404989ca7e0ab99b7da4712322b92af04104fb8ef9ec6c6ab5"


def child_proof(reverse):
    if reverse:
        return "4d07c26b0922a675e787a0a3344bdff1f704acc3584af2cd46c2702d7961ae78"
    return "7b475dcb25488a5978cf3d375fff69fc03b93c09649b0cd46405500262c3cb63"


def drawings(stock, indices=INDICES, marks=MARKS, originals=None):
    if originals is None:
        originals = {269: [33], 293: [34]}
    catalog = stock / "build/four-color/reference/configurations.v"
    require(digest(catalog)[0] ==
            "4842e9bdd94a2f8054e5c8002094eea099393051a984dd2fb755808f29c85fca",
            "source catalogue")
    os.environ["UM4CT_PYTHON_HOST_PREPARE"] = "1"
    ref = runpy.run_path(str(stock / "prover/four-color/experiment/structure-data.py"))
    disks = {}
    for name, program, original in ref["inputs"].read_catalog(catalog):
        i = int(name[2:])
        if i not in indices:
            continue
        require(list(original) == originals[i], "original mark")
        graph = ref["maps"].configuration(program, indices[i], with_map=True)
        ref["audit"](graph["dart_map"])
        require(tuple(graph["contract"]) == marks, "three marks in order")
        disks[i] = graph
    return disks


def prepare(stock, producer):
    require(stock != producer, "use a separate producer")
    disks = drawings(stock)
    terms = Terms()
    for side, index, cut in zip("hk", CHART[:2], align(disks, CHART), strict=True):
        terms.disk(side, disks[index], cut, marks=MARKS)
    for folder in ("prover", "definitions"):
        terms.write(producer / folder / "four-color/triangle-values.inc", folder == "prover")


def inputs(stock, work, name="cf293", old_mark="34", chosen=INDICES[293]):
    """Run the stock producer using a temporary copy of the parent mark list."""
    prepare_path = stock / "prover/four-color/experiment/diagram-batch.py"
    spec = importlib.util.spec_from_file_location("diagram_batch", prepare_path)
    pipeline = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(pipeline)
    source = stock / "build/four-color"
    pipeline.BASE = work / "generator"
    catalog = pipeline.BASE / "reference/configurations.v"
    catalog.parent.mkdir(parents=True)
    for tool in ("family-blocks", "swap-cost", "flip-certificate"):
        (pipeline.BASE / tool).symlink_to(source / tool)
    text = (source / "reference/configurations.v").read_text()
    old = f"Definition {name} := Config {old_mark}"
    require(text.count(old) == 1, "one definition")
    new = f"Definition {name} := Config " + " ".join(map(str, chosen))
    catalog.write_text(text.replace(old, new))
    [(_, indices)] = [
        (p, i) for n, p, i in pipeline.module("bulk-input").read_catalog(catalog)
        if n == name
    ]
    require(list(indices) == chosen, "contract used in discovery")
    saved = sys.argv
    try:
        sys.argv = [str(prepare_path), "--prepare-inputs-only",
                    "--configurations", name, "--input-cache", str(work / "inputs"),
                    "--output", str(work / "discovery")]
        pipeline.main()
    finally:
        sys.argv = saved
    [out] = (work / "inputs").glob(f"*/{name}/structure")
    return out


def make_module(stock, producer, work, reverse=False):
    disks = drawings(stock)
    align(disks, CHART)
    facts = runpy.run_path(str(stock / "prover/four-color/experiment/structure-input.py"))
    work.mkdir()
    parent = inputs(stock, work)
    for i, file in ((269, "child"), (293, "parent")):
        facts["write"](work / file, facts["witnesses"](disks[i]))
    require((work / "parent").read_bytes() == parent.read_bytes(), "same parent geometry")
    sp.run([stock / "build/four-color/flip-certificate", "--build-exclusion-challenge",
            "parent", "parent.umd"], cwd=work, check=True)
    require(digest(work / "parent.umd")[0] == PARENT, "parent checksum")
    record = batch(stock, producer, work / "inputs", work, work / "child",
                   ["cf293", "cf269"], "module", parent="cf293", module_sha=CHILD)
    require(record["proof_sha256"] == child_proof(reverse), "three-mark producer")
    # Obtain the expanded formula directly from the stock definition writer.
    # This file serves only as a syntax dictionary for urban_scan.
    control = work / "dictionary"
    control.mkdir()
    sp.run([stock / "build/four-color/flip-certificate", "--batch-exclusions",
            work / "module2/manifest", "proof"], cwd=control, check=True)
    require(digest(control / "proof.umd")[0] ==
            "001c1238d5bf7ec31a18019c968b0dcf64d8b447c838d351bf70982a10d8c4aa",
            "guard symbol dictionary")


def in_host(parent, host):
    """Expand the independently generated parent goal over the host definitions."""
    def rows(data):
        require(data[:8] == b"MiMATH\x00\x04", "challenge version")
        top, size = struct.unpack_from("<2Q", data, 8)
        end = 24 + 32 * size
        require(struct.unpack_from("<3Q", data, end) == (8, 7, top), "goal")
        return top, list(struct.iter_unpack("<4Q", data[24:end])), data[end+24:]

    target, basis, _ = rows(parent)
    top, initial, metadata = rows(host)
    require(top == 677 and len(initial) == 713 and initial[:134] == basis[:134],
            "common finitary signature")
    index = {}
    for a, f, x, y in initial:
        if a > max(f, x, y):
            index.setdefault((f, x, y), a)
    definitions = {a: (f, x, y) for a, f, x, y in basis if a > max(f, x, y)}
    translated = {i: i for i in range(107)}

    def expand(i):
        nonlocal top
        if i not in translated:
            key = tuple(expand(j) for j in definitions[i])
            if key not in index:
                top += 1
                index[key] = top
                initial.append((top, *key))
            translated[i] = index[key]
        return translated[i]

    goal = expand(target)
    require(top == goal, "at least one definition added")
    return (host[:8] + struct.pack("<2Q", top, len(initial))
            + b"".join(struct.pack("<4Q", *row) for row in initial)
            + struct.pack("<3Q", 8, 7, goal) + metadata)


def extract(stock, work, host):
    """Slice the 293 exclusion out of the unchanged proof in instruction order."""
    base = stock / "definitions/four-color/www/challenge.umd"
    require(digest(base)[0] ==
            "5d09e0b08ebd1b2378d0f4221a9f8b5cbd2e676a8ac06746f5f70df3a55d052c",
            "host challenge")
    parent = work / "parent.umd"
    require(digest(parent)[0] == PARENT, "original 293 goal")
    goal, proof = work / "p293.umd", work / "p293.ump"
    goal.write_bytes(in_host(parent.read_bytes(), base.read_bytes()))
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "slice"
        sp.run(["c++", "-std=c++17", "-O3", HERE.parent / "embedded/urban_slice.cpp",
                "-o", path], check=True)
        with host.open("rb") as src, proof.open("xb") as dst:
            sp.run([path, "190453201", goal], stdin=src, stdout=dst, check=True)
    require(digest(proof)[0] ==
            "148c5cd7027fe0ae040333295608ea32e5a802b72b2c6bee115bace387333f51",
            "proof of cf293")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    sub = parser.add_subparsers(dest="step", required=True)
    for name in ("terms", "generate"):
        child = sub.add_parser(name)
        child.add_argument("producer", type=Path)
        if name == "generate":
            child.add_argument("--reverse", action="store_true")
            child.add_argument("work", type=Path)
            child.add_argument("host", type=Path, help="uncompressed upstream stream")
    args = parser.parse_args()
    stock = args.stock.resolve()
    if args.step == "terms":
        prepare(stock, args.producer.resolve())
    else:
        make_module(stock, args.producer.resolve(), args.work.resolve(), args.reverse)
        extract(stock, args.work.resolve(), args.host.resolve())


if __name__ == "__main__":
    main()
