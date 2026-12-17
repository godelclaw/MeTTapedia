"""Write a single Lean file for the six-site floor to standard output."""

from argparse import ArgumentParser
from pathlib import Path
import re

MODULES = """
SevenSites Incidence FiveMinimum FiveProfiles OptimalLetters WidthBudget
SixFloor DistinctFive FourProfiles FullScore FiveColumns ZeroColumns ZeroPairs
FourToSix SignedCube SmallThreshold PureScores SignedMajority ThreeSigns
FullSigns NeutralCollision RegularColumns DualFaces FreeMarginals FourAnswers
PairCounts FullQuarters RegularFour ZeroEdges ZeroAlternatives ZeroPartners
ZeroStructure ZeroDifference SixMinimum
""".split()

# Exact closed statement of 9ae62fc9c353, including the unused width definition.
NAME = "OG.Sec7d19bbc3fe1f3c2a99a1b9f13bd0e4"
STATEMENT = """open Finset Classical in let W := fun n : ℕ ↦ Fin n → Fin 3; let slope := fun u : Fin 3 ↦ (u.val : ℚ) - 1; let wt := fun {n : ℕ} (z : W n) ↦ (univ.filter fun i : Fin n ↦ z i ≠ 1).card; let Span := fun (n : ℕ) (S : Finset (W n)) (c : ℚ) ↦ ∃ a : W n → ℚ, ∀ X : Fin n → ℚ, (∑ z ∈ S, a z * ∏ i : Fin n, (1 + slope (z i) * X i)) = (∏ i : Fin n, X i) + c; let allowed := fun c : ℚ ↦ c ≠ -3 ∧ c ≠ -1 ∧ c ≠ 1 ∧ c ≠ 3; ∀ (d : ℚ) (T : Finset (W 6)), allowed d → Span 6 T d → 23 ≤ T.card"""


def source(name):
    return Path(__file__).with_name(name + ".lean").read_text(encoding="utf-8")


def assemble(all_mathlib=False):
    if all_mathlib:
        yield "import Mathlib"
    else:
        for name in MODULES:
            for line in source(name).splitlines():
                if line.startswith("import Mathlib."):
                    yield line

    # Only the alphabet is needed from the seven-site incidence count.
    yield "namespace SignedFaces\nabbrev Letter := Fin 3\nend SignedFaces"
    incidence = source("Incidence")
    yield incidence[incidence.index("namespace SignedFaces.Incidence"):
                    incidence.index("def flip (z : Word)")]
    yield "end SignedFaces.Incidence"
    for name in MODULES[2:]:
        data = source(name)
        data = data[data.index("namespace SignedFaces."):]
        # Avoid name collisions when all of Mathlib is imported.
        data = re.sub(r"(?<!\.)\bslope\b", "Incidence.slope", data)
        yield re.sub(r"^#print .*?$", "", data, flags=re.MULTILINE).rstrip()
    yield f"theorem {NAME} : {STATEMENT} := SignedFaces.Cube.floor"


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", action="store_true", help="use import Mathlib")
    parser.add_argument("--axioms", action="store_true", help="append the axiom audit")
    args = parser.parse_args()
    print("\n".join(assemble(args.mathlib)))
    if args.axioms:
        print("#print axioms", NAME)
