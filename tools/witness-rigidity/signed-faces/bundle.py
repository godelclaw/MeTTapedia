"""Write a single Lean file for the six-site floor or a four-site lemma to standard output."""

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

# The two four-site children, in the order of the certified reduction.
RESULTS = {
    "floor": (NAME, STATEMENT, "SignedFaces.Cube.floor"),
    "regular": (
        "OG.Sa2a2683b9e6420070faf4147271b455a",
        """open Finset Classical in let W := Fin 4 → Fin 3; let s := fun u : Fin 3 => (u.val : ℚ) - 1; let F := fun z : W => ∀ j, z j ≠ 1; let D := fun z : W => univ.filter fun j => z j ≠ 1; ∀ (T : Finset W) (b : W → ℚ) (c : ℚ), c ≠ -3 ∧ c ≠ -1 ∧ c ≠ 1 ∧ c ≠ 3 → T.card = 9 → (∀ X : Fin 4 → ℚ, (∑ z ∈ T, b z * ∏ j, (1 + s (z j) * X j)) = (∏ j, X j) + c) → let A := T.filter F; let B := T.filter fun z => ¬F z; (A.card = 4 ∨ A.card = 8) ∧ (∀ z ∈ A, b z * (∏ j, s (z j)) * (A.card : ℚ) = 1) ∧ (A.card = 4 → ∀ i, ∃ j, j ≠ i ∧ ∀ u : Fin 3, u ≠ 1 → ∃ z ∈ B, z j = u) ∧ (A.card = 8 → ∀ z ∈ B, (D z).card = 0)""",
        """by
  intro _ _ _ _ T b c hc n e
  have v := SignedFaces.Cube.regular T b c hc n e
  exact ⟨v.size,v.main,v.clash,v.rest⟩""",
    ),
    "balanced": (
        "OG.S4926f755ac92e14e1dae72e39233be31",
        """open Finset Classical in let W := Fin 4 → Fin 3; let s := fun u : Fin 3 => (u.val : ℚ) - 1; let F := fun z : W => ∀ j, z j ≠ 1; let D := fun z : W => univ.filter fun j => z j ≠ 1; ∀ (T : Finset W) (b : W → ℚ), T.card = 9 → (∀ X : Fin 4 → ℚ, (∑ z ∈ T, b z * ∏ j, (1 + s (z j) * X j)) = ∏ j, X j) → (T.filter F).card = 4 → (∀ j, ∑ z ∈ T.filter F, s (z j) = 0) ∧ (∀ z ∈ T, (D z).card ≠ 3) ∧ 2 ≤ (T.filter fun z => (D z).card = 2).card ∧ (∀ z ∈ T.filter (fun z => (D z).card = 2), ∃ y ∈ T, y ≠ z ∧ D y = D z ∧ ((∀ w ∈ T, (D w).card ≠ 0) → b y = b z)) ∧ ((∀ z ∈ T, (D z).card ≠ 0) → ∀ z ∈ T.filter (fun z => (D z).card = 1), ∀ y ∈ T.filter (fun z => (D z).card = 1), y ≠ z → D y = D z → b z - b y = 1 ∨ b z - b y = -1)""",
        """by
  intro _ _ _ _ T b n e f
  have v := SignedFaces.Cube.balanced T b n (fun X => (e X).trans (add_zero _).symm) f
  exact ⟨v.half,v.gap,v.two,v.mates,v.difference⟩""",
    ),
}


def source(name):
    return Path(__file__).with_name(name + ".lean").read_text(encoding="utf-8")


def assemble(all_mathlib=False, result='floor'):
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
        if name == "RegularFour" and result == "regular":
            break
    theorem, statement, proof = RESULTS[result]
    yield f"theorem {theorem} : {statement} := {proof}"


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", action="store_true", help="use import Mathlib")
    parser.add_argument("--axioms", action="store_true", help="append the axiom audit")
    parser.add_argument("--result", choices=RESULTS, default="floor")
    args = parser.parse_args()
    print("\n".join(assemble(args.mathlib, args.result)))
    if args.axioms:
        print("#print axioms", RESULTS[args.result][0])
