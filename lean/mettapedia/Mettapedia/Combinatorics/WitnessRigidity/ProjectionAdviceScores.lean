import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max

/-!
# Advice for predicting an unknown input coordinate
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ProjectionAdvice
open Finset
open scoped Classical

variable {I A : Type*} [DecidableEq I] [Fintype I]

noncomputable section

abbrev Cube (I : Type*) := I → Bool

/-- A bounded response includes the mean of a randomized sign prediction. -/
structure Response (I : Type*) where
  value : Cube I → ℝ
  bound : ∀ x, |value x| ≤ 1

def bit (b : Bool) : ℝ := if b then 1 else -1

def tally (s : Finset I) (x : Cube I) : ℝ := ∑ i ∈ s, bit (x i)

def maj (s : Finset I) : Response I where
  value x := if 0 ≤ tally s x then 1 else -1
  bound _ := by split <;> simp

def projection (i : I) : Response I where
  value x := bit (x i)
  bound x := by simp [bit]; split <;> simp

def score (p : Response I) (i : I) : ℝ := ∑ x, bit (x i) * p.value x

def mass (s : Finset I) : ℝ := ∑ x, |tally s x|

def threshold (I : Type*) [Fintype I] (δ : ℝ) : ℝ := 2^Fintype.card I * δ

def Serves (δ : ℝ) (s : Finset I) (p : Response I) : Prop :=
  ∀ i ∈ s, threshold I δ ≤ score p i

theorem aggregate (s : Finset I) (p : Response I) :
    ∑ i ∈ s, score p i = ∑ x, tally s x * p.value x := by
  simp only [score,tally,sum_mul]
  rw [sum_comm]

theorem maximum (s : Finset I) (p : Response I) :
    ∑ i ∈ s, score p i ≤ mass s := by
  rw [aggregate]
  apply sum_le_sum
  intro x _
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (p.bound _)

theorem attains (s : Finset I) : ∑ i ∈ s, score (maj s) i = mass s := by
  rw [aggregate]
  apply sum_congr rfl
  intro x _
  simp only [maj]
  split
  next h => rw [abs_of_nonneg h,mul_one]
  next h => rw [abs_of_neg (not_le.mp h),mul_neg_one]

theorem perfect (i : I) : score (projection i) i = threshold I 1 := by
  have he (x : Cube I) : bit (x i) * (projection i).value x = 1 := by
    simp only [projection,bit]
    split <;> simp
  simp [score,he,threshold,Cube]

end

end Mettapedia.Combinatorics.WitnessRigidity.ProjectionAdvice
