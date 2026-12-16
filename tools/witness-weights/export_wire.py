"""Print the two four-child wire statements and their proofs as one Mathlib file."""
from pathlib import Path
import sys


def export():
    here = Path(__file__).resolve().parent
    theory = here.parents[1] / "lean/mettapedia/Mettapedia/ProbabilityTheory"
    bounds = (theory / "WitnessWeightsBounds.lean").read_text(encoding="utf-8")
    wire = (theory / "WitnessWeightsWire.lean").read_text(encoding="utf-8")
    statements = (here / "WireStatements.lean").read_text(encoding="utf-8")
    namespace = "Mettapedia.ProbabilityTheory.WitnessWeights.WireProfiles"
    # The final corollary about event probabilities uses reweight_bounds.
    # The two recursion statements only need the preceding algebra.
    start, boundary, _ = wire.partition("/-- Apply the exact colour bound")
    if not boundary or not start.startswith("import Mettapedia.ProbabilityTheory.WitnessWeightsBounds\n"):
        raise ValueError("Check the module boundaries before exporting")
    if not statements.startswith("import Mettapedia.ProbabilityTheory.WitnessWeightsWire\n"):
        raise ValueError("Unexpected dependencies in the statements")
    imports = bounds.split("/-!", 1)[0]
    body = start.split("\n", 1)[1] + "\nend " + namespace + "\n"
    body += statements.split("\n", 2)[2]
    return imports + body.replace(namespace, "ColourProfile")


if __name__ == "__main__":
    sys.stdout.buffer.write(export().encode("utf-8"))
