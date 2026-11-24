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

omit [IsProbabilityMeasure μ] in
/-- Restricting both partitions to an energy sublevel can only decrease
the low-precision to high-precision ratio. The cross-multiplied form
also covers a cap of measure zero. -/
theorem energy_cap_partition_cross_le (E : Ω → ℝ) (hE : Measurable E)
    {a b r : ℝ} (hab : a ≤ b)
    (ha : Integrable (fun x => Real.exp (-a * E x)) μ)
    (hb : Integrable (fun x => Real.exp (-b * E x)) μ) :
    let S : Set Ω := {x | E x < r}
    (∫ x in S, Real.exp (-a * E x) ∂μ) * (∫ x, Real.exp (-b * E x) ∂μ) ≤
      (∫ x in S, Real.exp (-b * E x) ∂μ) * (∫ x, Real.exp (-a * E x) ∂μ) := by
  intro S
  let f (x : Ω) := Real.exp (-a * E x)
  let g (x : Ω) := Real.exp (-b * E x)
  let c := Real.exp ((b-a)*r)
  have hS : MeasurableSet S := measurableSet_lt hE measurable_const
  have hfg (x : Ω) : f x = Real.exp ((b-a)*E x) * g x := by
    dsimp only [f,g]
    rw [← Real.exp_add]
    congr 1
    ring
  have hin : (∫ x in S, f x ∂μ) ≤ c * ∫ x in S, g x ∂μ := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on ha.integrableOn (hb.integrableOn.const_mul c) hS
    intro x hx
    change f x ≤ c * g x
    rw [hfg]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (le_of_lt hx) (sub_nonneg.mpr hab))) (Real.exp_nonneg _)
  have hout : c * (∫ x in Sᶜ, g x ∂μ) ≤ ∫ x in Sᶜ, f x ∂μ := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on (hb.integrableOn.const_mul c) ha.integrableOn hS.compl
    intro x hx
    change c * g x ≤ f x
    rw [hfg]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (le_of_not_gt hx) (sub_nonneg.mpr hab))) (Real.exp_nonneg _)
  have hp : (∫ x in S, f x ∂μ) * (∫ x in Sᶜ, g x ∂μ) ≤
      (∫ x in S, g x ∂μ) * (∫ x in Sᶜ, f x ∂μ) := by
    calc
      _ ≤ (c * ∫ x in S, g x ∂μ) * (∫ x in Sᶜ, g x ∂μ) :=
        mul_le_mul_of_nonneg_right hin (integral_nonneg (fun _ => Real.exp_nonneg _))
      _ = (∫ x in S, g x ∂μ) * (c * ∫ x in Sᶜ, g x ∂μ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hout (integral_nonneg (fun _ => Real.exp_nonneg _))
  change (∫ x in S, f x ∂μ) * (∫ x, g x ∂μ) ≤
    (∫ x in S, g x ∂μ) * (∫ x, f x ∂μ)
  rw [← integral_add_compl hS (show Integrable f μ from ha),
    ← integral_add_compl hS (show Integrable g μ from hb)]
  simpa only [mul_add, mul_comm (∫ x in S, g x ∂μ) (∫ x in S, f x ∂μ), add_le_add_iff_left]
    using hp

end Mettapedia.ProbabilityTheory.BoundedTiltComparison
