#!/usr/bin/env python3
"""Generate matched cost controls for nine actual fourth-spoke charge bounds.

The baseline checks nine specialised bounds. The shared control checks one
unrestricted-hat bound and transports it to the same nine conclusions.
This script generates Lean sources; it does not run Lean or claim timings.
The specialised checks come from Chris Emery's MIT-licensed Lean port of
Gonthier and Werner's formalization of the RSST discharging argument.
"""

import argparse
import re
from pathlib import Path

CASES = [5906, 5907, 5909, 5911, 5915, 5928, 5929, 5933]


def generate(reference: Path, package: Path, output: Path):
    checks = (reference / "FourColor/Present7Chk111.lean").read_text()
    cases = []
    for number in CASES:
        found = re.search(r"theorem c7_" + str(number) +
                          r"_4\s*:\s*(.*?) := by\n  decide \+kernel", checks, re.S)
        if not found:
            raise SystemExit("Reference check not found: " + str(number))
        cases.append(("old" + str(number), found.group(1)))
    cases.append(("oldRegional",
        "checkDbound2 theRedpart rf7 (hubcapRot 7 3 p7_5836r) (-2) = true"))
    old_proofs, old_bounds, shared_bounds = [], [], []
    for name, proposition in cases:
        found = re.fullmatch(r"checkDbound2 theRedpart rf7\s*"
            r"\(hubcapRot 7 3 (p7_\w+)\)\s*(\(-?\d+\)|-?\d+) = true", proposition.strip())
        if not found:
            raise SystemExit("Unexpected fourth-spoke statement: " + name)
        part, bound = found.groups()
        conclusion = "ChargeBound (hubcapRot 7 3 " + part + ") " + bound
        spacing = " " if name == "oldRegional" else "\n "
        old_proofs.append("theorem " + name + " :" + spacing + proposition +
                          " := by decide +kernel\n")
        old_bounds.append("theorem actual" + name +
            " (sound : RedpartSound theRedpart) : " + conclusion +
            " :=\n  ChargeBound.of_check sound rf7 (by decide +kernel) " + name + "\n")
        proof = "fourth_spoke sound (by decide +kernel) (by decide +kernel)"
        if int(bound.strip("()")) != -2:
            proof = "ChargeBound.mono (" + proof + ") (by decide +kernel)"
        shared_bounds.append("theorem actual" + name +
            " (sound : RedpartSound theRedpart) : " + conclusion + " :=\n  " + proof + "\n")
    baseline = ("import MettapediaFourColor.HubcapCharges\nimport FourColor.Present7Defs\n"
        "namespace FourColor.Sector7RunCostBaseline\n"
        "set_option maxRecDepth 100000\nset_option maxHeartbeats 1000000\n" +
        "\n".join(old_proofs + old_bounds) + "\nend FourColor.Sector7RunCostBaseline\n")
    shared = (package / "MettapediaFourColor/Sector7Run.lean").read_text().replace(
        "FourColor.Sector7Run", "FourColor.Sector7RunCostShared")
    shared = shared.replace("\nend FourColor.Sector7RunCostShared",
        "\n" + "\n".join(shared_bounds) + "\nend FourColor.Sector7RunCostShared")
    destination = output / "MettapediaFourColor"
    destination.mkdir(parents=True, exist_ok=True)
    for name, text in [("Sector7RunCostBaseline", baseline), ("Sector7RunCostShared", shared)]:
        (destination / (name + ".lean")).write_text(text)
    print("Generated matching controls for " + str(len(cases)) + " actual charge statements.")


def main():
    root = Path(__file__).resolve().parents[3]
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reference", type=Path, default=root / "lean/externals/fourcolor")
    parser.add_argument("--package", type=Path, default=root / "lean/fourcolor-classical")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    generate(args.reference, args.package, args.output)


if __name__ == "__main__":
    main()
