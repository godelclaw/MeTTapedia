import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mettapedia.Combinatorics.WitnessRigidity.ReadProductCoupling

/-!
# A quadratic transport inequality for equally distributed components
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ReadProduct
open Finset Real
open scoped Classical BigOperators

noncomputable section

variable {I X Z : Type*} {B : I → Type*} [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)]
variable {U : Finset I} {f : (∀ i, B i) → ℝ} {c : I → ℝ} {i : I}

variable [Fintype I] {E : Finset (∀ i, B i)} {l : ℕ} {t : ℝ}

variable {J : Type*} [Fintype J] [Fintype X] [Nonempty X]
variable {A : J → X → (∀ i, B i)}
variable {value : (J → (∀ i, B i)) → ℝ} {a : ℝ}
variable {cost : J → (∀ i, B i) → (∀ i, B i) → ℝ}

theorem quadratic {u v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w)
    (h : ∀ t : ℝ, 0 ≤ t → t*u ≤ v + t^2*w/8) :
    2 * (max u 0)^2 ≤ v*w := by
  by_cases hu : 0 < u
  · rw [max_eq_left hu.le]
    rcases hw.eq_or_lt with he|he
    · have hh := h ((v+1)/u) (by positivity)
      rw [← he,div_mul_cancel₀ _ hu.ne'] at hh
      linarith
    have hh := h (4*u/w) (by positivity)
    field_simp at hh
    linarith only [hh]
  rw [max_eq_right (not_lt.mp hu),zero_pow (by decide : 2 ≠ 0),mul_zero]
  exact mul_nonneg hv hw

theorem Prices.transport (hp : Prices value cost c) (hm : Marginals A)
    (h : E.Nonempty) (hl : Fintype.card (∀ i, B i) ≤ 2^l * E.card)
    (ha : ∀ u, (∀ j, u j ∈ E) → value u ≤ a) :
    2 * (max ((𝔼 x, value (fun j => A j x)) - a) 0)^2 ≤
      l * log 2 * ∑ i, (c i)^2 := by
  apply quadratic (mul_nonneg (by positivity) (log_nonneg (by norm_num))) (by positivity)
  intro t ht
  have he := hp.gap hm h hl ha ht
  simp_rw [mul_pow] at he
  rwa [← sum_div,← mul_sum] at he

end

end Mettapedia.Combinatorics.WitnessRigidity.ReadProduct
