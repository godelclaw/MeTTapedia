import Mettapedia.Combinatorics.WitnessRigidity.JointTestMarginals
import Mathlib.Analysis.Convex.Radon
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Only the interior of a coupling is free

Deleting any one row and one column preserves all distinctions
between plans with the same two marginals.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.JointTest
open Finset

variable {X Y I : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {π : X × Y → ℝ}

private theorem last_coord {a b : X → ℝ} (x : X)
    (ht : ∑ i, a i = ∑ i, b i) (h : ∀ i, i ≠ x → a i = b i) : ∀ i, a i = b i := by
  classical
  have he : ∑ i ∈ univ.erase x, a i = ∑ i ∈ univ.erase x, b i :=
    sum_congr rfl fun i hi => h i (mem_erase.mp hi).1
  intro i
  by_cases hi : i = x
  · rw [← add_sum_erase _ a (mem_univ x), ← add_sum_erase _ b (mem_univ x), he] at ht
    exact hi.symm ▸ add_right_cancel ht
  exact h i hi

abbrev Interior (x : X) (y : Y) := {i : X // i ≠ x} × {j : Y // j ≠ y}

def restrict (x : X) (y : Y) : (X × Y → ℝ) →ₗ[ℝ] (Interior x y → ℝ) where
  toFun π z := π (z.1.val,z.2.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype X] [Fintype Y] in
theorem restrict_continuous (x : X) (y : Y) : Continuous (restrict x y) :=
  continuous_pi fun z => continuous_apply (z.1.val,z.2.val)

theorem Joint.ext_restrict {ρ : X × Y → ℝ} (h : Joint p q π) (k : Joint p q ρ)
    (x : X) (y : Y) (he : restrict x y π = restrict x y ρ) : π = ρ := by
  ext ⟨i,j⟩
  apply last_coord (a := fun z => π (z,j)) (b := fun z => ρ (z,j)) x
    ((h.col j).trans (k.col j).symm) _ i
  intro a ha
  apply last_coord (a := fun z => π (a,z)) (b := fun z => ρ (a,z)) y
    ((h.row a).trans (k.row a).symm) _ j
  intro b hb
  exact congrFun he (⟨a,ha⟩,⟨b,hb⟩)

theorem interior_dim (x : X) (y : Y) :
    Module.finrank ℝ (Interior x y → ℝ) = (Fintype.card X - 1) * (Fintype.card Y - 1) := by
  classical
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod]
  simp [Ne, Fintype.card_subtype_compl]

end Mettapedia.Combinatorics.WitnessRigidity.JointTest
