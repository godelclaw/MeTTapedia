#!/usr/bin/env python3
"""Prepare the pinned reference with the shared Lean and Mathlib versions."""

import argparse
import json
from pathlib import Path
import subprocess

REVISION = "3db71e0a786a1f19be04c5266fe3d06fed216885"
SOURCE = "FourColor/Finitize.lean"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reference", type=Path,
                        default=Path(__file__).resolve().parents[2] / "externals/fourcolor")
    args = parser.parse_args()
    reference = args.reference.resolve()
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"],
                                       cwd=reference, text=True).strip()
    if revision != REVISION:
        raise SystemExit("Reference revision differs from the integration pin")
    def original(name):
        return subprocess.check_output(["git", "show", REVISION + ":" + name], cwd=reference)

    project = Path(__file__).resolve().parents[1]
    manifest = json.loads((project / "compositional/lake-manifest.json").read_text())
    manifest["name"] = "FourColor"
    manifest["packages"] = [pkg for pkg in manifest["packages"] if pkg["name"] != "FourColor"]
    prepared = {
        "lean-toolchain": (project / "lean-toolchain").read_bytes(),
        "lake-manifest.json": (json.dumps(manifest, indent=2) + "\n").encode(),
    }
    if (reference / SOURCE).read_bytes() != original(SOURCE):
        raise SystemExit("The reference needs its original Denumerable import for this toolchain")
    for name, data in prepared.items():
        current = (reference / name).read_bytes()
        if current not in (original(name), data):
            raise SystemExit("Preserving unrelated changes in " + name)
    for name, data in prepared.items():
        path = reference / name
        if path.read_bytes() != data:
            path.write_bytes(data)
    print("Pinned reference and dependency versions verified. Proof sources unchanged.")


if __name__ == "__main__":
    main()
