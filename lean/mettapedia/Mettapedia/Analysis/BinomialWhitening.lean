import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Error of the truncated inverse square root

The defect of the polynomial change of normal variables is a
probability mixture of powers of the original step matrix. The
shortest power has length one greater than the truncation order.
-/

set_option autoImplicit false
noncomputable section

namespace Mettapedia.Analysis.BinomialWhitening

open Polynomial Finset

def weight (n : ℕ) : ℝ := n.centralBinom / 4^n

@[simp] theorem weight_zero : weight 0 = 1 := by simp [weight]

theorem weight_pos (n : ℕ) : 0 < weight n := by
  have hn := Nat.centralBinom_pos n
  unfold weight
  positivity

theorem weight_le (n : ℕ) : weight n ≤ 1 := by
  rw [weight, div_le_one (by positivity)]
  exact_mod_cast Nat.centralBinom_le_four_pow n

theorem weight_step (n : ℕ) :
    2 * (n+1 : ℝ) * weight (n+1) = (2*n+1) * weight n := by
  have h : (n+1 : ℝ) * (n+1).centralBinom = 2 * (2*n+1) * n.centralBinom := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  rw [weight, weight, pow_succ]
  field_simp
  linarith

def root (l : ℕ) : ℝ[X] := ∑ k ∈ range (l+1), C (weight k) * X^k

@[simp] lemma root_zero : root 0 = 1 := by simp [root]

lemma root_step (l : ℕ) :
    root (l+1) = root l + C (weight (l+1)) * X^(l+1) := by
  rw [root, root, sum_range_succ]

lemma root_at_zero (l : ℕ) : (root l).eval 0 = 1 := by
  induction l with
  | zero => simp
  | succ l ih => simp [root_step, ih]

lemma derivative_root (l : ℕ) : root l - 2 * (1-X) * derivative (root l) =
    C ((2*l+1) * weight l) * X^l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [root_step, map_add, derivative_C_mul, derivative_X_pow,
      Nat.add_sub_cancel]
    rw [← weight_step] at ih
    simp only [map_mul, map_add, map_one, map_ofNat, map_natCast, Nat.cast_succ] at ih ⊢
    linear_combination ih

/-- Probability of the power of degree l + k + 1 in the defect. -/
def probability (l k : ℕ) : ℝ :=
  (2*l+1) * weight l * weight k / (l+k+1)

theorem probability_pos (l k : ℕ) : 0 < probability l k := by
  have := weight_pos l
  have := weight_pos k
  unfold probability
  positivity

def defect (l : ℕ) : ℝ[X] :=
  ∑ k ∈ range (l+1), C (probability l k) * X^(l+k+1)

lemma derivative_defect (l : ℕ) : derivative (defect l) =
    C ((2*l+1) * weight l) * X^l * root l := by
  rw [defect, derivative_sum, root, Finset.mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  have h : probability l k * ↑(l+k+1) = (2*l+1) * weight l * weight k := by
    rw [probability]
    push_cast
    field_simp
  rw [derivative_C_mul, derivative_X_pow, Nat.add_sub_cancel,
    ← mul_assoc, ← map_mul, h, map_mul, pow_add]
  ring

theorem defect_eq (l : ℕ) : 1 - (1-X) * root l ^ 2 = defect l := by
  let f := 1 - (1-X) * root l ^ 2 - defect l
  have h : derivative f = 0 := by
    dsimp [f]
    rw [map_sub, map_sub, derivative_one, derivative_mul, map_sub, derivative_one, derivative_X,
      sq, derivative_mul, derivative_defect, ← derivative_root]
    ring
  have he : f.eval 0 = 0 := by simp [f, root_at_zero, defect, eval_finsetSum]
  apply sub_eq_zero.mp
  change f = 0
  rw [eq_C_of_natDegree_eq_zero (derivative_eq_zero.mp h), coeff_zero_eq_eval_zero, he, map_zero]

theorem probability_sum (l : ℕ) : ∑ k ∈ range (l+1), probability l k = 1 := by
  have h := congrArg (eval (1 : ℝ)) (defect_eq l).symm
  simpa [defect, eval_finsetSum] using h

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- Partial sum for the inverse square root of 1-x. -/
def filterPoly (l : ℕ) (x : A) : A := ∑ k ∈ range (l+1), weight k • x^k

def error (l : ℕ) (x : A) : A := ∑ k ∈ range (l+1), probability l k • x^(l+k+1)

theorem aeval_root (l : ℕ) (x : A) : aeval x (root l) = filterPoly l x := by
  simp [root, filterPoly, Algebra.smul_def]

theorem aeval_defect (l : ℕ) (x : A) : aeval x (defect l) = error l x := by
  simp [defect, error, Algebra.smul_def]

/-- This identity applies in particular to real matrices of every size. -/
theorem whitening (l : ℕ) (x : A) :
    filterPoly l x * (1-x) * filterPoly l x = 1 - error l x := by
  have he : root l * (1-X) * root l = 1 - defect l := by
    rw [← defect_eq]
    ring
  simpa only [map_mul, map_sub, map_one, aeval_X, aeval_root, aeval_defect]
    using congrArg (aeval x) he

/-- Average length of the powers in the defect. -/
theorem mean_length (l : ℕ) :
    ∑ k ∈ range (l+1), probability l k * ↑(l+k+1) =
      (2*l+1 : ℝ) * weight l * ∑ k ∈ range (l+1), weight k := by
  rw [Finset.mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [probability]
  push_cast
  field_simp

end Mettapedia.Analysis.BinomialWhitening
