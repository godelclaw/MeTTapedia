/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.ProbabilityTheory.ExponentialTiltEntropy

/-!
# Bounded local insertions in a normalized law

Multiplication by `exp R` retains its normalizer exactly. If `|R| <= K`
almost everywhere under a probability law, any integrable exponential
source remains integrable after the insertion. Its logarithmic moment
changes by at most `2*K`: one contribution is the sourced integral and
the other is the normalization. The underlying law need not be Gaussian,
log-concave, a product, or independent of other parameters.

This compares a source before and after a bounded modification. It does
not bound the source moment under the unmodified law, nor spatial
correlations. In particular, using an extensive bound for `R` gives an
extensive comparison; locality must be supplied by the application.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
namespace Mettapedia.ProbabilityTheory.BoundedTiltComparison
open ExponentialTiltEntropy
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
lemma integrable_exp_add {F R : Ω → ℝ} {K : ℝ}
    (hF : Integrable (fun x => Real.exp (F x)) μ) (hR : AEMeasurable R μ)
    (hbound : ∀ᵐ x ∂μ, |R x| ≤ K) :
    Integrable (fun x => Real.exp (F x + R x)) μ := by
  have hFm : AEMeasurable F μ := by
    simpa only [Real.log_exp] using hF.aestronglyMeasurable.aemeasurable.log
  apply (hF.mul_const (Real.exp K)).mono' ((hFm.add hR).exp.aestronglyMeasurable)
  filter_upwards [hbound] with x hx
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Pi.add_apply, Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((le_abs_self _).trans hx)) (Real.exp_pos _).le

lemma integrable_exp {R : Ω → ℝ} {K : ℝ}
    (hR : AEMeasurable R μ) (hbound : ∀ᵐ x ∂μ, |R x| ≤ K) :
    Integrable (fun x => Real.exp (R x)) μ := by
  simpa using integrable_exp_add μ (F:=fun _ => 0) (by simp) hR hbound

theorem integrable_exp_tilted {F R : Ω → ℝ} {K : ℝ}
    (hF : Integrable (fun x => Real.exp (F x)) μ) (hR : AEMeasurable R μ)
    (hbound : ∀ᵐ x ∂μ, |R x| ≤ K) :
    Integrable (fun x => Real.exp (F x)) (μ.tilted R) := by
  rw [integrable_tilted_iff (integrable_exp μ hR hbound)]
  simpa only [Real.exp_add, smul_eq_mul, mul_comm] using integrable_exp_add μ hF hR hbound

theorem abs_log_partition_le {R : Ω → ℝ} {K : ℝ}
    (hR : AEMeasurable R μ) (hbound : ∀ᵐ x ∂μ, |R x| ≤ K) :
    |Real.log (∫ x, Real.exp (R x) ∂μ)| ≤ K := by
  have hh := abs_log_integral_exp_sub_le μ R (fun _ => 0)
    (integrable_exp μ hR hbound) (by simp) (by simpa using hbound)
  simpa only [Real.exp_zero, integral_const, probReal_univ, smul_eq_mul, mul_one,
    Real.log_one, sub_zero] using hh

theorem log_moment_tilted {F R : Ω → ℝ}
    (hR : Integrable (fun x => Real.exp (R x)) μ)
    (hFR : Integrable (fun x => Real.exp (F x + R x)) μ) :
    Real.log (∫ x, Real.exp (F x) ∂(μ.tilted R)) =
      Real.log (∫ x, Real.exp (F x + R x) ∂μ) - Real.log (∫ x, Real.exp (R x) ∂μ) := by
  rw [integral_exp_tilted R F]
  simp only [Pi.add_apply, add_comm (R _) (F _)]
  exact Real.log_div (integral_exp_pos hFR).ne' (integral_exp_pos hR).ne'

theorem abs_log_moment_tilted_sub {F R : Ω → ℝ} {K : ℝ}
    (hF : Integrable (fun x => Real.exp (F x)) μ) (hR : AEMeasurable R μ)
    (hbound : ∀ᵐ x ∂μ, |R x| ≤ K) :
    |Real.log (∫ x, Real.exp (F x) ∂(μ.tilted R)) -
      Real.log (∫ x, Real.exp (F x) ∂μ)| ≤ 2*K := by
  have he := integrable_exp μ hR hbound
  have hFR := integrable_exp_add μ hF hR hbound
  have h1 := abs_log_integral_exp_sub_le μ (fun x => F x+R x) F hFR hF (by
    simpa only [add_sub_cancel_left] using hbound)
  have h2 := abs_log_partition_le μ hR hbound
  rw [log_moment_tilted μ he hFR]
  have h := abs_sub (Real.log (∫ x,Real.exp (F x+R x) ∂μ)-Real.log (∫ x,Real.exp (F x) ∂μ))
    (Real.log (∫ x,Real.exp (R x) ∂μ))
  have heq : Real.log (∫ x,Real.exp (F x+R x) ∂μ) - Real.log (∫ x,Real.exp (R x) ∂μ) -
      Real.log (∫ x,Real.exp (F x) ∂μ) =
      (Real.log (∫ x,Real.exp (F x+R x) ∂μ)-Real.log (∫ x,Real.exp (F x) ∂μ)) -
      Real.log (∫ x,Real.exp (R x) ∂μ) := by ring
  rw [heq]
  linarith only [h,h1,h2]
end Mettapedia.ProbabilityTheory.BoundedTiltComparison
