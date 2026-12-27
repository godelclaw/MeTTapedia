import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators

/-!
# Splitting rational mass into unit slots
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CirculationRounding
open Finset
open scoped Classical

variable {X Y : Type*} {m g : ℕ}

/-- Length of the part of [0,x] in slot [i,i+1]. -/
def portion (x : ℚ) (i : ℕ) := min x (i+1 : ℚ) - min x i

theorem portion_bounds (x : ℚ) (i : ℕ) : 0 ≤ portion x i ∧ portion x i ≤ 1 := by
  unfold portion
  rcases le_total x i with h | h
  · rw [min_eq_left h, min_eq_left (by linarith : x ≤ i+1)]
    simp
  rw [min_eq_right h]
  rcases le_total x (i+1 : ℚ) with j | j
  · rw [min_eq_left j]
    constructor <;> linarith
  rw [min_eq_right j]
  constructor <;> linarith

theorem full {x : ℚ} {i : ℕ} (h : i+1 ≤ x) : portion x i = 1 := by
  rw [portion, min_eq_right h, min_eq_right (by linarith : (i : ℚ) ≤ x)]
  linarith

theorem started {x : ℚ} {i : ℕ} (h : 0 < portion x i) : i < x := by
  by_contra! le
  rw [portion, min_eq_left le, min_eq_left (by linarith : x ≤ i+1)] at h
  linarith

theorem total {x : ℚ} (lo : 0 ≤ x) (hi : x ≤ g) :
    ∑ i : Fin g, portion x i = x := by
  rw [Fin.sum_univ_eq_sum_range (portion x)]
  have sum : ∑ i ∈ range g, portion x i = min x g - min x 0 := by
    simpa [portion] using sum_range_sub (fun i => min x (i : ℚ)) g
  rw [sum, min_eq_right lo, min_eq_left hi, sub_zero]

def share (g : ℕ) (x : ℚ) (i : Fin g) := portion x i / x

theorem share_nonneg {x : ℚ} (h : 0 ≤ x) (i : Fin g) : 0 ≤ share g x i :=
  div_nonneg (portion_bounds x i).1 h

theorem share_total {x : ℚ} (lo : 0 < x) (hi : x ≤ g) :
    ∑ i : Fin g, share g x i = 1 := by
  unfold share
  rw [← sum_div, total lo.le hi, div_self lo.ne']

end Mettapedia.Combinatorics.WitnessRigidity.CirculationRounding
