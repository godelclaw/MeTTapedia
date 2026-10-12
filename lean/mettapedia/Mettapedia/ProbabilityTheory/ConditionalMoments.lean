/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance
/-!
# Moments under event conditioning

An event and its complement decompose the original expectation exactly.
Their covariance decomposition includes the product of the differences
between conditional means. Null events are allowed and contribute zero;
all normalizations use Mathlib's conditional measures.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Mettapedia.ProbabilityTheory.ConditionalMoments
open _root_.ProbabilityTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {s : Set Ω}

lemma memLp_cond {F : Ω → ℝ} {p : ℝ≥0∞} (hF : MemLp F p μ) : MemLp F p (cond μ s) := by
  by_cases hs : μ s=0
  · simp [cond_eq_zero_of_meas_eq_zero hs]
  · exact (hF.restrict s).smul_measure (ENNReal.inv_ne_top.mpr hs)

lemma covariance_eq_sub_zero_or_probability [IsZeroOrProbabilityMeasure μ]
    {F G : Ω → ℝ} (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    covariance F G μ=(∫x,F x*G x ∂μ)-(∫x,F x ∂μ)*(∫x,G x ∂μ) := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl|h
  · simp
  · exact covariance_eq_sub hF hG

/-- Cauchy--Schwarz for covariance under an arbitrary finite measure. -/
lemma covariance_sq_le_variance_mul [IsFiniteMeasure μ]
    {F G : Ω → ℝ} (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    covariance F G μ ^ 2 ≤ variance F μ * variance G μ := by
  have hp (t : ℝ) : 0≤variance F μ*(t*t)+(2*covariance F G μ)*t+variance G μ := by
    have h := variance_nonneg (X := fun x => t*F x+G x) (μ := μ)
    rw [variance_fun_add (hF.const_mul t) hG,variance_const_mul,covariance_const_mul_left] at h
    nlinarith
  have h := discrim_le_zero hp
  dsimp [discrim] at h
  nlinarith

lemma measure_smul_cond [IsFiniteMeasure μ] (hs : MeasurableSet s) :
    μ s • cond μ s=μ.restrict s := by
  ext t ht
  rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply ht,mul_comm]
  simpa only [inter_comm] using cond_mul_eq_inter hs t μ

lemma integral_cond_mul [IsFiniteMeasure μ] (hs : MeasurableSet s) (F : Ω → ℝ) :
    μ.real s*(∫x,F x ∂cond μ s)=∫x in s,F x ∂μ := by
  rw [measureReal_def,←smul_eq_mul,←integral_smul_measure,measure_smul_cond hs]

/-- Exact event/complement decomposition, with both original probability weights. -/
theorem integral_cond_partition [IsFiniteMeasure μ] (hs : MeasurableSet s)
    {F : Ω → ℝ} (hF : Integrable F μ) :
    (∫x,F x ∂μ)=μ.real s*(∫x,F x ∂cond μ s)+μ.real sᶜ*(∫x,F x ∂cond μ sᶜ) := by
  rw [integral_cond_mul hs,integral_cond_mul hs.compl,integral_add_compl hs hF]

/-- Total covariance on an event partition, retaining the covariance of the two conditional means. -/
theorem covariance_cond_partition [IsProbabilityMeasure μ] (hs : MeasurableSet s)
    {F G : Ω → ℝ} (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    covariance F G μ=
      μ.real s*covariance F G (cond μ s)+μ.real sᶜ*covariance F G (cond μ sᶜ)+
      μ.real s*μ.real sᶜ*
        ((∫x,F x ∂cond μ s)-(∫x,F x ∂cond μ sᶜ))*
        ((∫x,G x ∂cond μ s)-(∫x,G x ∂cond μ sᶜ)) := by
  rw [covariance_eq_sub_zero_or_probability hF hG,
    covariance_eq_sub_zero_or_probability (memLp_cond hF) (memLp_cond hG),
    covariance_eq_sub_zero_or_probability (memLp_cond hF) (memLp_cond hG)]
  rw [integral_cond_partition hs (F := fun x => F x*G x) (hF.integrable_mul hG),
    integral_cond_partition hs (hF.integrable (by norm_num)),
    integral_cond_partition hs (hG.integrable (by norm_num))]
  have hp : μ.real s+μ.real sᶜ=1 := by simpa using measureReal_add_measureReal_compl (μ := μ) hs
  have hq : μ.real sᶜ=1-μ.real s := by linarith
  rw [hq]
  ring

end Mettapedia.ProbabilityTheory.ConditionalMoments
