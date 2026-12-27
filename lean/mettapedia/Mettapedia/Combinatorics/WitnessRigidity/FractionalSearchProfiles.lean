import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact fractional obstructions on compressed column profiles

Coordinates index input orbits. A profile counts how many restrictions
land in each orbit. A row template has a multiplicity of each profile.
The profile may be primitive, with its common factor absorbed in the
multiplicity. All accounting in the certificate uses natural numbers.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FractionalSearch
open Finset
open scoped Classical

variable {I J R : Type*} [Fintype I] [Fintype J] [Fintype R]

noncomputable section

def evaluate (profile : I → ℕ) (u : I → ℝ) :=
  ∑ i, (profile i : ℝ) * u i

def bill (profile : J → I → ℕ) (u : I → ℝ) (mult : J → ℕ) :=
  ∑ j, (mult j : ℝ) * max (evaluate (profile j) u) 0

structure Tiling (profile : J → I → ℕ) (mult : R → J → ℕ) (target : I → ℕ)
    (price : R → ℕ) (amount : J → ℕ) (scale : ℕ) : Prop where
  capacity : ∀ j, amount j ≤ ∑ r, price r * mult r j
  balance : ∀ i, ∑ j, amount j * profile j i = scale * target i

variable {profile : J → I → ℕ} {mult : R → J → ℕ} {target : I → ℕ}
    {price : R → ℕ} {amount : J → ℕ} {scale : ℕ}

theorem exact_mass (t : Tiling profile mult target price amount scale) (u : I → ℝ) :
    (scale : ℝ) * evaluate target u = ∑ j, (amount j : ℝ) * evaluate (profile j) u := by
  unfold evaluate
  simp_rw [mul_sum,← mul_assoc]
  rw [sum_comm (s := (univ : Finset J))]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_mul]
  have e := congrArg (Nat.cast : ℕ → ℝ) (t.balance i)
  push_cast at e
  rw [e]

theorem obstruction (t : Tiling profile mult target price amount scale)
    (u : I → ℝ) (k : R → ℝ) (bounds : ∀ r, bill profile u (mult r) ≤ k r) :
    (scale : ℝ) * evaluate target u ≤ ∑ r, (price r : ℝ) * k r := by
  rw [exact_mass t]
  apply le_trans _ (sum_le_sum fun r _ =>
    mul_le_mul_of_nonneg_left (bounds r) (Nat.cast_nonneg (price r)))
  unfold bill
  simp_rw [mul_sum,← mul_assoc]
  rw [sum_comm (s := (univ : Finset R))]
  refine sum_le_sum fun j _ => ?_
  rw [← sum_mul]
  apply (mul_le_mul_of_nonneg_left (le_max_left _ 0) (Nat.cast_nonneg (amount j))).trans
  apply mul_le_mul_of_nonneg_right _ (le_max_right ..)
  exact_mod_cast t.capacity j

end

end Mettapedia.Combinatorics.WitnessRigidity.FractionalSearch
