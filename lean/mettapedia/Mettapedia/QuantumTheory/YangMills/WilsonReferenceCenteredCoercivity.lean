import Mathlib.Analysis.Convex.Deriv
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedNormalizerHessian

/-!
# Centered bounds for the normalized Wilson reference

The radial correction to a normalized kernel has a supporting line in the
mean length. Its second-order lower bound about a regular center extends
to every endpoint of the mean curve, including zero.
-/

namespace Mettapedia.QuantumTheory.YangMills.WilsonReferenceCenteredCoercivity

open Set
open scoped RealInnerProductSpace
open SU2WilsonAveragedNormalizer SU2WilsonAveragedNormalizerHessian

private theorem radialRemainder_tangent_le (s x y : ℝ) :
    deriv (radialRemainder s) x * (y - x) ≤ radialRemainder s y - radialRemainder s x := by
  have hconv : ConvexOn ℝ univ (radialRemainder s) :=
    convexOn_univ_of_deriv2_nonneg
      (fun z => (hasDerivAt_radialRemainder s z).differentiableAt)
      (fun z => (hasDerivAt_deriv_radialRemainder s z).differentiableAt)
      (fun z => by
        rw [Function.iterate_succ_apply', Function.iterate_one,
          (hasDerivAt_deriv_radialRemainder s z).deriv]
        exact mul_nonneg (sq_nonneg s) (radialVariance_nonneg (s*z)))
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have h := hconv.deriv_le_slope (mem_univ x) (mem_univ y) hxy
      (hasDerivAt_radialRemainder s x).differentiableAt
    rw [slope_def_field] at h
    exact (le_div_iff₀ (sub_pos.mpr hxy)).mp h
  · simp
  · have h := hconv.slope_le_deriv (mem_univ y) (mem_univ x) hyx
      (hasDerivAt_radialRemainder s x).differentiableAt
    rw [slope_def_field] at h
    have hh := (div_le_iff₀ (sub_pos.mpr hyx)).mp h
    rw [← neg_sub x y, mul_neg]
    linarith only [hh]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem norm_sub_tangent_le (q₀ q₁ v : V) (hcenter : (1/2 : ℝ) ≤ ‖q₀‖) :
    ‖q₁‖ - ‖q₀‖ - ⟪q₀, v⟫ / ‖q₀‖ ≤ ‖q₁ - q₀‖^2 + ‖q₁ - q₀ - v‖ := by
  have hr : 0 < ‖q₀‖ := by linarith
  let d := q₁ - q₀
  have hsum : q₀ + d = q₁ := by
    dsimp [d]
    abel
  have hsq : ‖q₁‖^2 = ‖q₀‖^2 + 2*⟪q₀, d⟫ + ‖d‖^2 := by
    rw [← hsum, norm_add_sq_real]
  have ht : ‖q₁‖ - ‖q₀‖ ≤ ⟪q₀, d⟫ / ‖q₀‖ + ‖d‖^2 / (2*‖q₀‖) := by
    rw [← div_div, ← add_div]
    apply (le_div_iff₀ hr).mpr
    nlinarith only [hsq, sq_nonneg (‖q₁‖ - ‖q₀‖)]
  have hquad : ‖d‖^2 / (2*‖q₀‖) ≤ ‖d‖^2 :=
    (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ) < 2) hr)).mpr
      (le_mul_of_one_le_right (sq_nonneg _) (by linarith))
  have hlin : (⟪q₀, d⟫ - ⟪q₀, v⟫) / ‖q₀‖ ≤ ‖d - v‖ := by
    rw [← inner_sub_right]
    exact (div_le_iff₀ hr).mpr (by simpa [mul_comm] using real_inner_le_norm q₀ (d - v))
  change ‖q₁‖ - ‖q₀‖ - ⟪q₀, v⟫ / ‖q₀‖ ≤ ‖d‖^2 + ‖d - v‖
  rw [sub_div] at hlin
  linarith only [ht, hquad, hlin]

/-- Lower bound for the exact kernel radial correction after subtraction of
its linear response at a regular mean. The final mean is unrestricted. -/
theorem radialRemainder_centered_lower {s : ℝ} (hs : 0 ≤ s)
    (q₀ q₁ v : V) (hcenter : (1/2 : ℝ) ≤ ‖q₀‖) :
    -16 * (‖q₁ - q₀‖^2 + ‖q₁ - q₀ - v‖) ≤
      radialRemainder s ‖q₁‖ - radialRemainder s ‖q₀‖ -
        deriv (radialRemainder s) ‖q₀‖ * (⟪q₀, v⟫ / ‖q₀‖) := by
  have hr : 0 < ‖q₀‖ := by linarith
  have hslope := radialRemainder_first_bounds hs hr
  have hderiv : -16 ≤ deriv (radialRemainder s) ‖q₀‖ :=
    ((le_div_iff₀ hr).mpr (by linarith : -16*‖q₀‖ ≤ -8)).trans hslope.1
  calc
    _ ≤ deriv (radialRemainder s) ‖q₀‖ * (‖q₁ - q₀‖^2 + ‖q₁ - q₀ - v‖) :=
      mul_le_mul_of_nonneg_right hderiv (by positivity)
    _ ≤ deriv (radialRemainder s) ‖q₀‖ * (‖q₁‖ - ‖q₀‖ - ⟪q₀, v⟫ / ‖q₀‖) :=
      mul_le_mul_of_nonpos_left (norm_sub_tangent_le q₀ q₁ v hcenter) hslope.2
    _ ≤ _ := by
      rw [mul_sub]
      exact sub_le_sub_right (radialRemainder_tangent_le s ‖q₀‖ ‖q₁‖) _

/-- A mean curve with speed at most A and acceleration at most A squared
on the unit interval pays a quadratic lower error at its starting mean. -/
theorem radialRemainder_centered_ray_lower {s A : ℝ} (hs : 0 ≤ s)
    (q₀ q₁ v : V) (hcenter : (1/2 : ℝ) ≤ ‖q₀‖) (hchord : ‖q₁ - q₀‖ ≤ A)
    (haccel : ‖q₁ - q₀ - v‖ ≤ A^2/2) :
    -24*A^2 ≤ radialRemainder s ‖q₁‖ - radialRemainder s ‖q₀‖ -
      deriv (radialRemainder s) ‖q₀‖ * (⟪q₀, v⟫ / ‖q₀‖) := by
  refine le_trans ?_ (radialRemainder_centered_lower hs q₀ q₁ v hcenter)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hchord 2
  linarith only [hsq, haccel]

end Mettapedia.QuantumTheory.YangMills.WilsonReferenceCenteredCoercivity
