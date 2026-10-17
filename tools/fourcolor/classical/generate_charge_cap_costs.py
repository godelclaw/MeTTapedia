#!/usr/bin/env python3
"""Generate matched costs for the retained arity-eleven five-unit bounds.

Both controls prove the same semantic charge statements against the same
prepared dependencies. The baseline checks each specialised part; the
shared control applies the existing universal transfer cap. No compiler is
invoked by this generator. Reference mathematics and source statements are
due to Gonthier and Werner, through Chris Emery's Lean port.
"""

import argparse
import hashlib
import json
from pathlib import Path

from semantic_hubcaps import selected_cases


def generate(reference: Path, output: Path):
    cases = selected_cases(reference, 11, cap_five=True)
    queries = [q for row in cases.values() for q in row["queries"]
               if q.get("universal_cap", False) and
               q["name"] == q["representative"]]
    if len(queries) != 275:
        raise ValueError("Unexpected set of previously retained cap checks")
    output.mkdir(parents=True, exist_ok=True)
    generated = []
    for kind in ("Baseline", "Shared"):
        namespace = "FourColor.ChargeCapCost" + kind
        lines = ["import MettapediaFourColor.ChargeCapFive",
                 "import FourColor.Present11Defs", "", "namespace " + namespace,
                 "set_option maxRecDepth 100000",
                 "set_option maxHeartbeats 1000000", ""]
        for query in queries:
            name = query["name"]
            if kind == "Baseline":
                lines.extend([f"theorem {name} : {query['expression']} = true := by",
                              "  decide +kernel", ""])
            lines.extend([
                f"theorem actual_{name} (sound : RedpartSound theRedpart) :",
                f"    ChargeBound ({query['part_expression']}) 5 :="])
            if kind == "Baseline":
                lines.append(f"  ChargeBound.of_check sound rf11 rfl {name}")
            else:
                lines.append("  ChargeBound.five sound _")
            lines.append("")
        lines.append("end " + namespace)
        data = ("\n".join(lines) + "\n").encode()
        path = output / ("ChargeCapCost" + kind + ".lean")
        path.write_bytes(data)
        generated.append(dict(kind=kind, source_sha256=hashlib.sha256(data).hexdigest(),
                              semantic_conclusions=len(queries)))
    (output / "generated-cost-sources.json").write_text(
        json.dumps(generated, indent=2) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reference", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    generate(args.reference.resolve(), args.output.resolve())


if __name__ == "__main__":
    main()
