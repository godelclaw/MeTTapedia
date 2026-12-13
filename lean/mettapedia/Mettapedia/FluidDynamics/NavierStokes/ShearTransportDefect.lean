module

public import Mettapedia.FluidDynamics.NavierStokes.SignedFrequencyOrbit
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# A signed shear test for Fourier reconstruction

A horizontal unit-frequency shear shifts a vertical wave from `(n, 0, 0)`
to `(n, ±1, 0)`. For `n ≥ 2` the change of orbit size reduces the
reconstructed convection coefficient to at most one quarter of its fluid value.
The maximum error over opposite inputs diverges even in the presence of
an arbitrary odd term and a bounded even correction.

The Fourier identification of the coefficients, the lower bound on
convection and boundedness of the chart correction are external inputs.
-/

@[expose] public section

noncomputable section

open Filter

namespace Mettapedia.FluidDynamics.NavierStokes.ShearTransportDefect

/-- Trigonometric frame multiplier with the common normalization omitted. -/
def multiplier (m : ℕ) (k : Fin 3 → ℤ) : ℝ :=
  ((signedOrbit k).card * (1 + ∑ i, (k i : ℝ) ^ 2) ^ m)⁻¹

/-- Closed form of the multiplier ratio for a shear shift at frequency `n ≥ 2`. -/
def ratio (m n : ℕ) : ℝ :=
  (6 * (1 + (n : ℝ) ^ 2) ^ m) / (24 * (2 + (n : ℝ) ^ 2) ^ m)

/-- Either unit shift replaces an orbit of size six by one of size twenty-four. -/
theorem multiplier_div_axis (m : ℕ) {n : ℕ} (hn : 2 ≤ n) {b : ℤ} (hb : |b| = 1) :
    multiplier m ![n, b, 0] / multiplier m ![n, 0, 0] = ratio m n := by
  have hn' : (n : ℤ) ≠ 0 := by omega
  have hb' := (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp hb
  unfold multiplier ratio
  rw [inv_div_inv, card_signedOrbit_axis hn',
    card_signedOrbit_pair hn' (by omega) (by omega) (by omega)]
  have he : (b : ℝ) ^ 2 = 1 := by
    rcases hb' with rfl | rfl <;> norm_num
  have hadd (x : ℝ) : 1 + (x + 1) = 2 + x := by linarith
  simp [Fin.sum_univ_three, he, hadd]

/-- The extra Sobolev weight can only decrease the ratio. -/
theorem ratio_le_quarter (m n : ℕ) : ratio m n ≤ 1 / 4 := by
  unfold ratio
  apply (div_le_iff₀ (by positivity)).2
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + (n : ℝ) ^ 2)
    (add_le_add_left (by norm_num : (1 : ℝ) ≤ 2) ((n : ℝ) ^ 2)) m
  linarith

section Seminorm

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The even part of a pair of residuals is bounded by the larger norm. -/
theorem norm_le_max_norm_add_norm_sub (x y : E) :
    ‖x‖ ≤ max ‖x + y‖ ‖x - y‖ := by
  have h := norm_add_le (x + y) (x - y)
  rw [add_add_sub_cancel, ← two_smul ℝ x, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
  linarith only [h, le_max_left ‖x + y‖ ‖x - y‖, le_max_right ‖x + y‖ ‖x - y‖]

/-- A coefficient error survives arbitrary odd terms. Only the even remainder
can reduce the lower bound. This estimate works for any real multiplier. -/
theorem multiplier_error_le_max (r : ℝ) (B C L : E) :
    |1 - r| * ‖B‖ - ‖C‖ ≤ max ‖(1 - r) • B + C + L‖ ‖(1 - r) • B + C - L‖ := by
  refine le_trans ?_ (norm_le_max_norm_add_norm_sub _ L)
  simpa [norm_smul, Real.norm_eq_abs] using norm_sub_norm_le ((1 - r) • B) (-C)

end Seminorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For convection of norm at least `n / 2`, at least one sign retains an
error of at least `3 * n / 8` minus the norm of the even chart correction. -/
theorem signed_lower_bound (m n : ℕ) (B C L : E) (hB : (n : ℝ) / 2 ≤ ‖B‖) :
    3 * (n : ℝ) / 8 - ‖C‖ ≤
      max ‖(1 - ratio m n) • B + C + L‖ ‖(1 - ratio m n) • B + C - L‖ := by
  refine le_trans ((sub_le_sub_iff_right _).mpr ?_) (multiplier_error_le_max (ratio m n) B C L)
  have hr : 3 / 4 ≤ |1 - ratio m n| :=
    le_trans (by linarith [ratio_le_quarter m n]) (le_abs_self _)
  linarith only [mul_le_mul hr hB (by positivity) (abs_nonneg _)]

/-- The larger error diverges along the entire sequence of frequencies. -/
theorem tendsto_signed_error (m : ℕ) (B C L : ℕ → E) {M : ℝ}
    (hB : ∀ n : ℕ, 2 ≤ n → (n : ℝ) / 2 ≤ ‖B n‖)
    (hC : ∀ n : ℕ, 2 ≤ n → ‖C n‖ ≤ M) :
    Tendsto (fun n => max ‖(1 - ratio m n) • B n + C n + L n‖
      ‖(1 - ratio m n) • B n + C n - L n‖) atTop atTop := by
  refine tendsto_atTop.2 fun K => ?_
  obtain ⟨k, hk⟩ := exists_nat_gt (8 * (K + M) / 3)
  filter_upwards [eventually_ge_atTop k, eventually_ge_atTop 2] with n hkn hn
  refine le_trans ?_ (signed_lower_bound m n (B n) (C n) (L n) (hB n hn))
  linarith only [hk, (Nat.cast_le (α := ℝ)).mpr hkn, hC n hn]

/-- No uniform bound holds for both signs, even after dropping finitely many modes. -/
theorem unbounded_signed_error (m : ℕ) (B C L : ℕ → E) {M : ℝ}
    (hB : ∀ n : ℕ, 2 ≤ n → (n : ℝ) / 2 ≤ ‖B n‖)
    (hC : ∀ n : ℕ, 2 ≤ n → ‖C n‖ ≤ M) (N : ℕ) (K : ℝ) :
    ∃ n ≥ N, 2 ≤ n ∧
      K < max ‖(1 - ratio m n) • B n + C n + L n‖
              ‖(1 - ratio m n) • B n + C n - L n‖ := by
  have h := (tendsto_signed_error m B C L hB hC).eventually (eventually_gt_atTop K)
  exact ((eventually_ge_atTop N).and ((eventually_ge_atTop 2).and h)).exists

end Mettapedia.FluidDynamics.NavierStokes.ShearTransportDefect
