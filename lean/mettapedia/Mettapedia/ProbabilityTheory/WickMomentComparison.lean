import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Approximate Gaussian moment recursion

An error in the integration-by-parts recursion can be priced once per
contracted pair. The bound uses the moment order and the entry bound of
the covariance, independently of the number of random coordinates.
-/

set_option autoImplicit false

noncomputable section

open Finset

namespace Mettapedia.ProbabilityTheory.WickMomentComparison

variable {ι : Type*}

/-- Remove one factor and pair it with the leading coordinate. Indexing
the slots keeps the multiplicities of coincident coordinates. -/
def contract (C : ι → ι → ℝ) (moment : List ι → ℝ) (i : ι) (xs : List ι) : ℝ :=
  ∑ j : Fin xs.length, C i xs[j] * moment (xs.eraseIdx j)

/-- The error at order `k+2` receives the new defect and `k+1`
copies of the previous error two orders down. -/
def errorBudget (D : ℝ) (defect : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => defect 1
  | k + 2 => defect (k + 2) + (k + 1 : ℕ) * D * errorBudget D defect k

private lemma errorBudget_succ (D : ℝ) (defect : ℕ → ℝ) (k : ℕ) :
    errorBudget D defect (k + 1) =
      defect (k + 1) + k * D * errorBudget D defect (k - 1) := by
  cases k <;> simp [errorBudget]

/-- Compare moments through order `N` to any exact Wick recursion
with the same zeroth moment. The order-dependent defect allows a
smaller error for even orders. -/
theorem moment_error_le (C : ι → ι → ℝ) (actual wick : List ι → ℝ)
    (D : ℝ) (defect : ℕ → ℝ) (N : ℕ)
    (hD : 0 ≤ D) (hC : ∀ i j, |C i j| ≤ D)
    (hzero : actual [] = wick [])
    (hexact : ∀ i xs, xs.length + 1 ≤ N → wick (i :: xs) = contract C wick i xs)
    (happrox : ∀ i xs, xs.length + 1 ≤ N →
      |actual (i :: xs) - contract C actual i xs| ≤ defect (xs.length + 1))
    (xs : List ι) (hxs : xs.length ≤ N) :
    |actual xs - wick xs| ≤ errorBudget D defect xs.length := by
  cases xs with
  | nil => simp [hzero, errorBudget]
  | cons i xs =>
    have hnext : xs.length + 1 ≤ N := hxs
    have he (j : Fin xs.length) :
        |actual (xs.eraseIdx j) - wick (xs.eraseIdx j)| ≤
          errorBudget D defect (xs.length - 1) := by
      simpa only [List.length_eraseIdx_of_lt j.isLt] using
        moment_error_le C actual wick D defect N hD hC hzero hexact happrox (xs.eraseIdx j)
          (Nat.le_trans (List.length_eraseIdx_le _ _) (Nat.le_of_succ_le hnext))
    have hsplit : actual (i :: xs) - wick (i :: xs) =
        (actual (i :: xs) - contract C actual i xs) +
        ∑ j : Fin xs.length, C i xs[j] * (actual (xs.eraseIdx j) - wick (xs.eraseIdx j)) := by
      rw [hexact i xs hnext]
      simp only [contract, mul_sub, sum_sub_distrib]
      ring
    calc
      _ ≤ |actual (i :: xs) - contract C actual i xs| +
          |∑ j : Fin xs.length, C i xs[j] * (actual (xs.eraseIdx j) - wick (xs.eraseIdx j))| := by
        rw [hsplit]
        exact abs_add_le _ _
      _ ≤ defect (xs.length + 1) +
          ∑ j : Fin xs.length, D * errorBudget D defect (xs.length - 1) := by
        apply add_le_add (happrox i xs hnext)
        exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => by
          rw [abs_mul]
          exact mul_le_mul (hC _ _) (he j) (abs_nonneg _) hD)
      _ = _ := by
        simp [List.length_cons, errorBudget_succ, mul_assoc]
termination_by xs.length
decreasing_by
  have hle := List.length_eraseIdx_le xs (j : ℕ)
  simp_all [List.length_cons]
  omega

/-- Even and odd orders propagate separately. Changing defects on
orders of the other parity leaves the bound unchanged. -/
theorem errorBudget_congr_on_parity (D : ℝ) (defect other : ℕ → ℝ)
    (k : ℕ) (h : ∀ j, j ≤ k → j % 2 = k % 2 → defect j = other j) :
    errorBudget D defect k = errorBudget D other k := by
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => exact h 1 (Nat.le_refl _) rfl
    | succ k =>
      rw [errorBudget, errorBudget, h _ (Nat.le_refl _) rfl]
      congr 2
      exact errorBudget_congr_on_parity D defect other k fun j hj hjp =>
        h j (by omega) (by omega)
termination_by k

theorem errorBudget_mul (D a : ℝ) (defect : ℕ → ℝ) (k : ℕ) :
    errorBudget D (fun j => a * defect j) k = a * errorBudget D defect k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [errorBudget]
  | one => rfl
  | more k h _ =>
    simp only [errorBudget, h]
    ring

/-- Errors at even orders inherit the even scale, even if the available
recursion error on odd orders has a larger scale. -/
theorem moment_error_le_of_parity (C : ι → ι → ℝ) (actual wick : List ι → ℝ)
    (D evenScale oddScale : ℝ) (defect : ℕ → ℝ) (N : ℕ)
    (hD : 0 ≤ D) (hC : ∀ i j, |C i j| ≤ D)
    (hzero : actual [] = wick [])
    (hexact : ∀ i xs, xs.length + 1 ≤ N → wick (i :: xs) = contract C wick i xs)
    (happrox : ∀ i xs, xs.length + 1 ≤ N →
      |actual (i :: xs) - contract C actual i xs| ≤
        (if (xs.length + 1) % 2 = 0 then evenScale else oddScale) * defect (xs.length + 1))
    (xs : List ι) (hxs : xs.length ≤ N) :
    |actual xs - wick xs| ≤
      (if xs.length % 2 = 0 then evenScale else oddScale) * errorBudget D defect xs.length := by
  let scaled := fun j => (if j % 2 = 0 then evenScale else oddScale) * defect j
  let a := if xs.length % 2 = 0 then evenScale else oddScale
  have h := moment_error_le C actual wick D scaled N hD hC hzero hexact happrox xs hxs
  have hb : errorBudget D scaled xs.length =
      errorBudget D (fun j => a * defect j) xs.length :=
    errorBudget_congr_on_parity D _ _ _ fun j _ hj => by simp [scaled, a, hj]
  rw [hb, errorBudget_mul] at h
  exact h

end Mettapedia.ProbabilityTheory.WickMomentComparison
