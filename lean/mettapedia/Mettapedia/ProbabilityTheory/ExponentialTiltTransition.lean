/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.ProbabilityTheory.BoundedTiltComparison
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Order.IntermediateValue

/-!
# Equal-mass parameters of normalized exponential tilts

Bounds on unnormalized mass in an event give pressure control at the
parameter where the event has a prescribed normalized mass. A finite
convex combination of logarithmic moment bounds keeps their exact
linear cost.
A square-integrable bound after a conditional integration also controls
the mass of an event in the normalized tilt.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Finset
open scoped BigOperators

namespace Mettapedia.ProbabilityTheory.ExponentialTiltTransition

open BoundedTiltComparison ExponentialTiltEntropy

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

private theorem continuousOn_integral_exp_mul [IsFiniteMeasure μ]
    {R : Ω → ℝ} {K : ℝ}
    (hR : AEMeasurable R μ) (hRK : ∀ᵐ x ∂μ, |R x| ≤ K) :
    ContinuousOn (fun t : ℝ => ∫ x, Real.exp (t * R x) ∂μ) (Set.Icc 0 1) := by
  apply continuousOn_of_dominated (bound := fun _ => Real.exp K)
  · intro t _
    exact (hR.const_mul t).exp.aestronglyMeasurable
  · intro t ht
    filter_upwards [hRK] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    calc
      t * R x ≤ |t * R x| := le_abs_self _
      _ ≤ K := by
        rw [abs_mul, abs_of_nonneg ht.1]
        exact (mul_le_mul ht.2 hx (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  · exact integrable_const _
  · exact Eventually.of_forall (fun x => (continuous_id.mul continuous_const).rexp.continuousOn)

/-- When the normalized mass of a measurable event drops across `q`,
it equals `q` at an interior parameter. A mass bound for that same
event controls the full pressure there. -/
theorem exists_tilt_mass_eq_pressure_between [IsProbabilityMeasure μ]
    {R : Ω → ℝ} {C : Set Ω} (hC : MeasurableSet C)
    {K L U q : ℝ} (hL : 0 ≤ L) (hq : 0 < q)
    (hR : AEMeasurable R μ) (hRK : ∀ᵐ x ∂μ, |R x| ≤ K)
    (h₀ : q < μ.real C)
    (h₁ : (∫ x in C, Real.exp (R x) ∂μ) < q * ∫ x, Real.exp (R x) ∂μ)
    (hmean : -L ≤ ∫ x, R x ∂μ)
    (hcap : ∀ t ∈ Set.Icc (0 : ℝ) 1, (∫ x in C, Real.exp (t * R x) ∂μ) ≤ Real.exp U) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      (μ.tilted (fun x => t * R x)).real C = q ∧
      -L ≤ Real.log (∫ x, Real.exp (t * R x) ∂μ) ∧
      Real.log (∫ x, Real.exp (t * R x) ∂μ) ≤ U - Real.log q := by
  let Z (t : ℝ) := ∫ x, Real.exp (t * R x) ∂μ
  let ZC (t : ℝ) := ∫ x in C, Real.exp (t * R x) ∂μ
  let f (t : ℝ) := ZC t - q * Z t
  have hf : ContinuousOn f (Set.Icc 0 1) :=
    (continuousOn_integral_exp_mul (μ.restrict C)
      (hR.mono_measure Measure.restrict_le_self)
      (ae_mono Measure.restrict_le_self hRK)).sub
      (continuousOn_const.mul (continuousOn_integral_exp_mul μ hR hRK))
  have hf₀ : 0 < f 0 := by
    simpa [f, ZC, Z, Measure.real, mul_one] using sub_pos.mpr h₀
  have hf₁ : f 1 < 0 := by
    simpa [f, ZC, Z] using sub_neg.mpr h₁
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' zero_le_one hf
    (show (0 : ℝ) ∈ Set.Icc (f 1) (f 0) from ⟨hf₁.le, hf₀.le⟩)
  have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := by
    constructor
    · refine lt_of_le_of_ne ht.1 ?_
      intro ht0
      exact (ne_of_gt hf₀) ((congrArg f ht0).trans hft)
    · refine lt_of_le_of_ne ht.2 ?_
      intro ht1
      exact (ne_of_lt hf₁) ((congrArg f ht1.symm).trans hft)
  have hZeq : ZC t = q * Z t := sub_eq_zero.mp hft
  have hLt : ∀ᵐ x ∂μ, |t * R x| ≤ K := by
    filter_upwards [hRK] with x hx
    rw [abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_mul ht.2 hx (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have he := integrable_exp μ (hR.const_mul t) hLt
  have hZpos : 0 < Z t := integral_exp_pos he
  refine ⟨t, ht', ?_, ?_, ?_⟩
  · rw [Measure.real, tilted_apply_eq_ofReal_integral' _ hC, integral_div]
    change (ENNReal.ofReal (ZC t / Z t)).toReal = q
    rw [hZeq, mul_div_cancel_right₀ _ hZpos.ne', ENNReal.toReal_ofReal hq.le]
  · have hRint : Integrable R μ :=
      (MemLp.of_bound (p := 1) hR.aestronglyMeasurable K
        (by simpa only [Real.norm_eq_abs] using hRK)).integrable le_rfl
    have h := mean_le_log_integral_exp μ (fun x => t * R x) (hRint.const_mul t) he
    rw [integral_const_mul] at h
    exact (by nlinarith only [hmean, ht.1, ht.2, hL,
      mul_nonneg ht.1 (show 0 ≤ (∫ x, R x ∂μ) + L by linarith)] :
      -L ≤ t * (∫ x, R x ∂μ)).trans h
  · have hc := hcap t ht
    change ZC t ≤ Real.exp U at hc
    rw [hZeq] at hc
    have hl := Real.log_le_log (mul_pos hq hZpos) hc
    rw [Real.log_mul hq.ne' hZpos.ne', Real.log_exp] at hl
    linarith only [hl]

/-- Taking a finite convex combination of source fields preserves their
logarithmic moment budget with the same convex weights. -/
theorem integral_exp_convexCombination_le {ι : Type*}
    (s : Finset ι) (w b : ι → ℝ) (F : ι → Ω → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw₁ : ∑ i ∈ s, w i = 1)
    (hF : ∀ i ∈ s, AEMeasurable (F i) μ)
    (hi : ∀ i ∈ s, Integrable (fun x => Real.exp (F i x)) μ)
    (hb : ∀ i ∈ s, (∫ x, Real.exp (F i x) ∂μ) ≤ Real.exp (b i)) :
    (∫ x, Real.exp (∑ i ∈ s, w i * F i x) ∂μ) ≤ Real.exp (∑ i ∈ s, w i * b i) := by
  let C := ∑ i ∈ s, w i * b i
  let F₀ (i : ι) (x : Ω) := F i x - b i
  let g (i : ι) (x : Ω) := Real.exp (F₀ i x)
  let f (x : Ω) := Real.exp (∑ i ∈ s, w i * F₀ i x)
  let G (x : Ω) := ∑ i ∈ s, w i * g i x
  have hgi (i : ι) (h : i ∈ s) : Integrable (g i) μ := by
    simpa only [g, F₀, Real.exp_sub] using (hi i h).div_const (Real.exp (b i))
  have hgl (i : ι) (h : i ∈ s) : (∫ x, g i x ∂μ) ≤ 1 := by
    simp only [g, F₀, Real.exp_sub, integral_div]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    simpa only [one_mul] using hb i h
  have hdom (x : Ω) : f x ≤ G x := by
    exact convexOn_exp.map_sum_le hw hw₁ (fun _ _ => Set.mem_univ _) (p := fun i => F₀ i x)
  have hig : Integrable G μ := integrable_finsetSum _ (fun i h => (hgi i h).const_mul (w i))
  have hfm : AEStronglyMeasurable f μ := by
    apply AEMeasurable.aestronglyMeasurable
    apply AEMeasurable.exp
    have hterm (i : ι) (hi : i ∈ s) : AEMeasurable (fun x => w i * F₀ i x) μ :=
      ((hF i hi).sub aemeasurable_const).const_mul (w i)
    convert Finset.aemeasurable_sum s hterm using 1
    ext x
    simp only [Finset.sum_apply]
  have hif : Integrable f μ := hig.mono' hfm (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hdom x)
  have hfl : (∫ x, f x ∂μ) ≤ 1 := calc
    _ ≤ ∫ x, G x ∂μ := integral_mono hif hig hdom
    _ = ∑ i ∈ s, w i * (∫ x, g i x ∂μ) := by
      rw [show (∫ x, G x ∂μ) = ∫ x, ∑ i ∈ s, w i * g i x ∂μ by rfl,
        integral_finsetSum _ (fun i h => (hgi i h).const_mul (w i))]
      simp_rw [integral_const_mul]
    _ ≤ 1 := by
      rw [← hw₁]
      exact sum_le_sum fun i h => by
        simpa only [mul_one] using (mul_le_mul_of_nonneg_left (hgl i h) (hw i h))
  have hsplit (x : Ω) : Real.exp (∑ i ∈ s, w i * F i x) = Real.exp C * f x := by
    rw [← Real.exp_add]
    congr 1
    simp only [C, F₀, mul_sub, sum_sub_distrib]
    ring
  simp_rw [hsplit]
  rw [integral_const_mul]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hfl (Real.exp_nonneg C)

/-- A nonnegative `L²` envelope for a restricted tilted integral gives
a square-root event bound with the original full normalizer. The envelope
can be obtained after integrating variables invisible to `B`. -/
theorem tilted_inter_real_le_of_restricted_integral_le [IsProbabilityMeasure μ]
    {R g : Ω → ℝ} {B Q : Set Ω} (hB : MeasurableSet B) (hQ : MeasurableSet Q)
    (he : Integrable (fun x => Real.exp (R x)) μ)
    (hg : MemLp g 2 μ) (hg₀ : 0 ≤ᵐ[μ] g)
    (hdom : (∫ x in B ∩ Q, Real.exp (R x) ∂μ) ≤ ∫ x in B, g x ∂μ) :
    (μ.tilted R).real (B ∩ Q) ≤
      Real.sqrt (μ.real B) * Real.sqrt (∫ x, g x ^ 2 ∂μ) / ∫ x, Real.exp (R x) ∂μ := by
  have hz := integral_exp_pos he
  have hsq : Integrable (fun x => g x ^ 2) μ :=
    (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hg
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ.restrict B)
    Real.HolderConjugate.two_two (f := fun _ => 1) (g := g)
    (ae_of_all _ fun _ => zero_le_one) (ae_mono Measure.restrict_le_self hg₀)
    (memLp_const (1 : ℝ)) (by simpa using hg.mono_measure (Measure.restrict_le_self (s := B)))
  have hcs : (∫ x in B, g x ∂μ) ≤
      Real.sqrt (μ.real B) * Real.sqrt (∫ x in B, g x ^ 2 ∂μ) := by
    simpa [Real.rpow_two, Real.sqrt_eq_rpow, one_div, Measure.real, Measure.restrict_apply_univ]
      using hholder
  have hnum := hdom.trans <| hcs.trans <|
    mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (setIntegral_le_integral hsq (ae_of_all _ fun _ => sq_nonneg _)))
      (Real.sqrt_nonneg _)
  rw [Measure.real, tilted_apply_eq_ofReal_integral' _ (hB.inter hQ), integral_div,
    ENNReal.toReal_ofReal (div_nonneg (integral_nonneg (fun _ => Real.exp_nonneg _)) hz.le)]
  exact div_le_div_of_nonneg_right hnum hz.le

/-- An exponential moment bounds a marked event whenever the score
dominates the tilted exponent on that event. The denominator is the
unrestricted tilted partition. -/
theorem tilted_real_le_of_score_gap [IsProbabilityMeasure μ]
    {R F : Ω → ℝ} {B : Set Ω} (hB : MeasurableSet B) {L K : ℝ}
    (hR : Integrable (fun x => Real.exp (R x)) μ)
    (hF : Integrable (fun x => Real.exp (F x)) μ)
    (hgap : ∀ᵐ x ∂μ.restrict B, R x + L ≤ F x)
    (hmoment : (∫ x, Real.exp (F x) ∂μ) ≤ Real.exp K) :
    (μ.tilted R).real B ≤ Real.exp (K - L) / ∫ x, Real.exp (R x) ∂μ := by
  have hZ := integral_exp_pos hR
  have hnum : (∫ x in B, Real.exp (R x) ∂μ) ≤ Real.exp (K - L) := calc
    _ ≤ ∫ x in B, Real.exp (F x) / Real.exp L ∂μ := by
      apply integral_mono_ae hR.integrableOn (hF.integrableOn.div_const _)
      filter_upwards [hgap] with x hx
      rw [← Real.exp_sub, Real.exp_le_exp]
      linarith only [hx]
    _ ≤ Real.exp (K - L) := by
      rw [integral_div, Real.exp_sub]
      exact div_le_div_of_nonneg_right
        ((setIntegral_le_integral hF (ae_of_all _ fun _ => Real.exp_nonneg _)).trans hmoment)
        (Real.exp_nonneg _)
  rw [Measure.real, tilted_apply_eq_ofReal_integral' _ hB, integral_div,
    ENNReal.toReal_ofReal (div_nonneg (integral_nonneg (fun _ => Real.exp_nonneg _)) hZ.le)]
  exact div_le_div_of_nonneg_right hnum hZ.le

end Mettapedia.ProbabilityTheory.ExponentialTiltTransition
