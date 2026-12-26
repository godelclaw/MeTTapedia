import Mettapedia.Combinatorics.WitnessRigidity.MonicTriple
import Mathlib.Tactic.LinearCombination

/-!
# Detecting rank three in every characteristic

A matrix of monomials with no vanishing minor of order two has
every minor of order three nonzero. The exponent identities use
the six permutations in the order of the determinant formula.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Monic
open Matrix

variable {Γ R J : Type*} [AddCommGroup Γ]

def NoTie (u : R → J → Γ) :=
  ∀ x y, x ≠ y → ∀ i j, i ≠ j → u x i + u y j ≠ u x j + u y i

variable {u : Fin 3 → Fin 3 → Γ}

theorem separate (h : NoTie u) : Apart
    (u 0 0 + u 1 1 + u 2 2) (u 0 1 + u 1 2 + u 2 0) (u 0 2 + u 1 0 + u 2 1)
    (u 0 0 + u 1 2 + u 2 1) (u 0 1 + u 1 0 + u 2 2) (u 0 2 + u 1 1 + u 2 0) := by
  unfold Apart
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> intro eq
  · rw [add_assoc, add_assoc (u 0 0)] at eq
    exact h 1 2 (by decide) 1 2 (by decide) (add_left_cancel eq)
  · exact h 0 1 (by decide) 0 1 (by decide) (add_right_cancel eq)
  · rw [add_right_comm, add_right_comm (u 0 2)] at eq
    exact h 0 2 (by decide) 0 2 (by decide) (add_right_cancel eq)
  · rw [add_right_comm, add_right_comm (u 0 0)] at eq
    exact h 0 2 (by decide) 1 0 (by decide) (add_right_cancel eq)
  · rw [add_assoc, add_assoc (u 0 1)] at eq
    exact h 1 2 (by decide) 2 0 (by decide) (add_left_cancel eq)
  · exact h 0 1 (by decide) 1 2 (by decide) (add_right_cancel eq)
  · exact h 0 1 (by decide) 2 0 (by decide) (add_right_cancel eq)
  · rw [add_right_comm, add_right_comm (u 0 1)] at eq
    exact h 0 2 (by decide) 2 1 (by decide) (add_right_cancel eq)
  · rw [add_assoc, add_assoc (u 0 2)] at eq
    exact h 1 2 (by decide) 0 1 (by decide) (add_left_cancel eq)

variable [IsAddTorsionFree Γ] (K : Type*) [Field K]

theorem minor_ne (h : NoTie u) : (matrix K u).det ≠ 0 := by
  have ne := entries K (separate h) (by ac_rfl)
  intro z
  apply ne
  simp only [entry_add]
  rw [det_fin_three] at z
  simp only [matrix, of_apply] at z
  linear_combination z

end Mettapedia.Combinatorics.WitnessRigidity.Monic
