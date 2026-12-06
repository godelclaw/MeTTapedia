/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# A tail bound from a measure-preserving translation

The midpoint density bound is needed only on the event in the numerator.
The denominator integrates over the entire space. The two translated
densities and the midpoint density are evaluated with the same base measure.
-/

open MeasureTheory

namespace Mettapedia.ProbabilityTheory.DensityTranslationTail

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A midpoint density bound and a lower bound on the half log-density
ratio give a one-sided tail. Only the translation in the favored
direction needs to preserve the base measure. -/
theorem setIntegral_div_le (F : Ω → ℝ) (hF : Integrable F μ) (hp : ∀ x, 0 < F x)
    {φ : Ω ≃ᵐ Ω} (hφ : MeasurePreserving φ μ μ) (ψ : Ω → Ω)
    {B : Set Ω} (hB : MeasurableSet B) {cost gain : ℝ}
    (hmid : ∀ x ∈ B, (F x)^2 ≤ Real.exp (2*cost)*F (φ x)*F (ψ x))
    (hgain : ∀ x ∈ B, Real.exp (2*gain)*F (ψ x) ≤ F (φ x)) :
    (∫ x in B, F x ∂μ)/(∫ x, F x ∂μ) ≤ Real.exp (cost-gain) := by
  have hpoint (x : Ω) (hx : x ∈ B) :
      F x ≤ Real.exp (cost-gain)*F (φ x) := by
    have hback : F (ψ x) ≤ Real.exp (-(2*gain))*F (φ x) := by
      rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _), mul_comm]
      exact hgain x hx
    have hcmp := mul_le_mul_of_nonneg_left hback
      (mul_nonneg (Real.exp_nonneg (2*cost)) (hp (φ x)).le)
    have hcalc :
        Real.exp (2*cost)*F (φ x)*(Real.exp (-(2*gain))*F (φ x)) =
          (Real.exp (cost-gain)*F (φ x))^2 := by
      rw [mul_pow, ← Real.exp_nat_mul]
      push_cast
      rw [show (2:ℝ)*(cost-gain)=2*cost+ -(2*gain) by ring, Real.exp_add]
      ring
    rw [hcalc] at hcmp
    exact (sq_le_sq₀ (hp x).le (mul_nonneg (Real.exp_nonneg _) (hp (φ x)).le)).mp
      ((hmid x hx).trans hcmp)
  let Z := ∫ x, F x ∂μ
  have hZ : 0 ≤ Z := integral_nonneg (fun x => (hp x).le)
  rcases hZ.eq_or_lt with hZ | hZ
  · simp [← hZ, Z, Real.exp_nonneg]
  apply (div_le_iff₀ hZ).mpr
  have hcomp := hφ.integrable_comp_of_integrable hF
  calc
    _ ≤ ∫ x in B, Real.exp (cost-gain)*F (φ x) ∂μ :=
      setIntegral_mono_on hF.integrableOn (hcomp.const_mul _).integrableOn hB hpoint
    _ = Real.exp (cost-gain)*(∫ x in B, F (φ x) ∂μ) := integral_const_mul _ _
    _ ≤ Real.exp (cost-gain)*(∫ x, F (φ x) ∂μ) :=
      mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hcomp (ae_of_all _ (fun x => (hp (φ x)).le)))
        (Real.exp_nonneg _)
    _ = _ := by rw [hφ.integral_comp' F]

end Mettapedia.ProbabilityTheory.DensityTranslationTail
