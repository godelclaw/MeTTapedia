import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# A signed shear test for a Fourier reconstruction

A horizontal unit-frequency shear shifts the vertical wave from (n,0,0)
to (n,±1,0). For n ≥ 2 the signed-permutation orbit sizes are 6 and 24.
The covariance multiplier at squared frequency s is proportional to
1 / (orbit size * (1+s)^m). The two residuals have the same quadratic
term and opposite linear terms.

The Fourier and chart computations in the manuscript supply the hypotheses
on the convection norm and the chart remainder. Here we prove the multiplier
bound and the resulting norm obstruction in any real normed space.
-/

namespace Mettapedia.FluidDynamics.NavierStokes.ShearTransportDefect

noncomputable section

/-- Ratio of the output and input multipliers after cancelling the common factor. -/
def ratio (m n : ℕ) : ℝ :=
  (6 * (1 + (n : ℝ)^2)^m) / (24 * (2 + (n : ℝ)^2)^m)

theorem ratio_le_quarter (m n : ℕ) : ratio m n ≤ 1 / 4 := by
  unfold ratio
  apply (div_le_iff₀ (by positivity)).2
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + (n : ℝ)^2)
    (show 1 + (n : ℝ)^2 ≤ 2 + (n : ℝ)^2 by linarith) m
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At least one choice of sign retains a large error, even with an arbitrary
sign-changing term L. B is convection and C is the even chart correction. -/
theorem signed_lower_bound (m n : ℕ) (B C L : E) (hB : (n : ℝ) / 2 ≤ ‖B‖) :
    3 * (n : ℝ) / 8 - ‖C‖ ≤
      max ‖(1 - ratio m n) • B + C + L‖ ‖(1 - ratio m n) • B + C - L‖ := by
  let R := (1 - ratio m n) • B + C
  have h₁ : 3 * (n : ℝ) / 8 ≤ ‖(1 - ratio m n) • B‖ := by
    have hr := ratio_le_quarter m n
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 1 - ratio m n)]
    nlinarith [mul_nonneg (show 0 ≤ 1 / 4 - ratio m n by linarith) (norm_nonneg B)]
  have h₂ : ‖(1 - ratio m n) • B‖ ≤ ‖R‖ + ‖C‖ := by
    simpa [R] using norm_sub_le R C
  have h₃ := norm_add_le (R + L) (R - L)
  rw [add_add_sub_cancel, ← two_smul ℝ R, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h₃
  change _ ≤ max ‖R + L‖ ‖R - L‖
  linarith [le_max_left ‖R + L‖ ‖R - L‖, le_max_right ‖R + L‖ ‖R - L‖]

/-- A fixed bound on the chart correction cannot give any uniform error
bound for both signed inputs, even after discarding finitely many modes. -/
theorem unbounded_signed_error (m : ℕ) (B C L : ℕ → E) {M : ℝ}
    (hB : ∀ n : ℕ, 2 ≤ n → (n : ℝ) / 2 ≤ ‖B n‖)
    (hC : ∀ n : ℕ, 2 ≤ n → ‖C n‖ ≤ M) (N : ℕ) (K : ℝ) :
    ∃ n ≥ N, 2 ≤ n ∧
      K < max ‖(1 - ratio m n) • B n + C n + L n‖
              ‖(1 - ratio m n) • B n + C n - L n‖ := by
  obtain ⟨k, hk⟩ := exists_nat_gt (8 * (K + M) / 3)
  let n := k + N + 2
  have hn : 2 ≤ n := by unfold n; omega
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast (show k ≤ n by unfold n; omega)
  refine ⟨n, by unfold n; omega, hn, lt_of_lt_of_le ?_
    (signed_lower_bound m n (B n) (C n) (L n) (hB n hn))⟩
  linarith [hC n hn]

end

end Mettapedia.FluidDynamics.NavierStokes.ShearTransportDefect
