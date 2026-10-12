/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.CondVar
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance
/-!
# Conditional moments and variance decomposition

An event and its complement decompose the original expectation exactly.
Their covariance decomposition includes the product of the differences
between conditional means. Null events are allowed and contribute zero;
all normalizations use Mathlib's conditional measures.

Conditional expectation is an orthogonal variance projection. A one-sided
estimate on one projected mean gives an explicit two-block variance bound,
without an independence hypothesis on the two conditioning sigma-algebras.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
open scoped ENNReal
namespace Mettapedia.ProbabilityTheory.ConditionalMoments
open _root_.ProbabilityTheory
section Events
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

end Events

section Projections

variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {m m₁ m₂ : MeasurableSpace Ω} {μ : @Measure Ω m₀}
  [IsProbabilityMeasure μ] {F G : Ω → ℝ}

lemma variance_sub_condExp_add (hm : m≤m₀) (hF : MemLp F 2 μ) :
    variance (F-μ[F | m]) μ+variance (μ[F | m]) μ=variance F μ := by
  have he : variance (F-μ[F | m]) μ=∫x,(F x-μ[F | m] x)^2 ∂μ := by
    rw [variance_eq_sub (hF.sub (hF.condExp (by norm_num)))]
    simp only [Pi.sub_apply,Pi.pow_apply]
    rw [integral_sub (hF.integrable (by norm_num)) integrable_condExp,integral_condExp hm]
    simp only [sub_self,zero_pow (by decide : 2≠0),sub_zero]
  rw [he]
  have h := integral_condVar_add_variance_condExp hm hF
  rw [condVar,integral_condExp hm] at h
  exact h

lemma variance_sub_condExp_le (hm : m≤m₀) (hF : MemLp F 2 μ) :
    variance (F-μ[F | m]) μ≤variance F μ := by
  have h := variance_sub_condExp_add (m₀ := m₀) (μ := μ) hm hF
  linarith [variance_nonneg (μ[F | m]) μ]

lemma variance_sub_le_two_mul (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    variance (F-G) μ≤2*(variance F μ+variance G μ) := by
  have h := variance_nonneg (F+G) μ
  rw [variance_add hF hG] at h
  rw [variance_sub hF hG]
  linarith

/-- A one-sided estimate for the mean left by one conditional projection
gives a two-block variance inequality, with an explicit nonsharp constant. -/
lemma two_block_variance_le (hm₁ : m₁≤m₀) (hm₂ : m₂≤m₀)
    (hF : MemLp F 2 μ) {D : ℝ} (hD : 0≤D)
    (hmean : variance (μ[F | m₁]) μ≤
      D*variance (μ[F | m₁]-μ[μ[F | m₁] | m₂]) μ) :
    variance F μ≤(1+2*D)*
      (variance (F-μ[F | m₁]) μ+variance (F-μ[F | m₂]) μ) := by
  let U : Ω → ℝ := F-μ[F | m₁]
  let R : Ω → ℝ := F-μ[F | m₂]
  let V : Ω → ℝ := U-μ[U | m₂]
  have hP := hF.condExp (show (1:ENNReal)≤2 by norm_num) (m := m₁)
  have hU : MemLp U 2 μ := hF.sub hP
  have hR : MemLp R 2 μ := hF.sub (hF.condExp (by norm_num))
  have hV : MemLp V 2 μ := hU.sub (hU.condExp (by norm_num))
  have he : (μ[F | m₁]-μ[μ[F | m₁] | m₂])=ᵐ[μ] R-V := by
    filter_upwards [condExp_sub (hF.integrable (by norm_num)) (hP.integrable (by norm_num)) m₂] with x hx
    change μ[U | m₂] x=μ[F | m₂] x-μ[μ[F | m₁] | m₂] x at hx
    dsimp only [R,V,U,Pi.sub_apply]
    linarith
  rw [variance_congr he] at hmean
  have hv : variance V μ≤variance U μ := variance_sub_condExp_le (m₀ := m₀) (μ := μ) hm₂ hU
  have hb := variance_sub_le_two_mul (m₀ := m₀) (μ := μ) hR hV
  have ht := variance_sub_condExp_add (m₀ := m₀) (μ := μ) hm₁ hF
  have hu0 := variance_nonneg U μ
  have hr0 := variance_nonneg R μ
  change variance U μ+variance (μ[F | m₁]) μ=variance F μ at ht
  change variance F μ≤(1+2*D)*(variance U μ+variance R μ)
  have h1 := mul_le_mul_of_nonneg_left hb hD
  have h2 := mul_le_mul_of_nonneg_left hv (show 0≤2*D by positivity)
  nlinarith

end Projections

/-! ## Exact conditioning of positive product densities -/


lemma integrable_continuous {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f : C(X,ℝ)) : Integrable f μ := by
  have hf : MemLp f 1 μ := MemLp.of_bound f.continuous.aestronglyMeasurable ‖f‖
    (ae_of_all _ f.norm_coe_le_norm)
  exact hf.integrable le_rfl

section CompactProducts
variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [FirstCountableTopology X]
  [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] [SecondCountableTopology Y]
  (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology Y] in
lemma continuous_integral_compact (F : X × Y → ℝ) (hF : Continuous F) :
    Continuous (fun x => ∫y,F (x,y) ∂ν) := by
  let f : C(X × Y,ℝ) := ⟨F,hF⟩
  apply continuous_of_dominated (bound := fun _ => ‖f‖)
  · intro x;exact (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · intro x;exact ae_of_all _ (fun y => f.norm_coe_le_norm (x,y))
  · exact integrable_const _
  · exact ae_of_all _ (fun y => hF.comp (continuous_id.prodMk continuous_const))

omit [FirstCountableTopology X] in
lemma integral_exp_pos_compact (H : X → ℝ) (hH : Continuous H) :
    0<∫x,Real.exp (H x) ∂μ := by
  rw [integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le)
    (integrable_continuous μ ⟨_,hH.rexp⟩)]
  have hs : Function.support (fun x => Real.exp (H x))=Set.univ := by
    ext x;simp [Real.exp_ne_zero]
  simp [hs]

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology Y] in
lemma continuous_integral_tilted_fiber (H F : X × Y → ℝ)
    (hH : Continuous H) (hF : Continuous F) :
    Continuous (fun x => ∫y,F (x,y) ∂ν.tilted (fun y => H (x,y))) := by
  have he (x : X) : (∫y,F (x,y) ∂ν.tilted (fun y => H (x,y)))=
      (∫y,Real.exp (H (x,y))*F (x,y) ∂ν)/(∫y,Real.exp (H (x,y)) ∂ν) := by
    rw [integral_tilted]
    simp only [smul_eq_mul,div_mul_eq_mul_div]
    rw [integral_div]
  simp_rw [he]
  exact (continuous_integral_compact ν _ (hH.rexp.mul hF)).div
    (continuous_integral_compact ν _ hH.rexp)
    (fun x => (integral_exp_pos_compact ν _ (hH.comp (continuous_const.prodMk continuous_id))).ne')

/-- A normalized fiber integral is the conditional expectation under the
actual joint tilted law. The exterior sigma-algebra is generated by the
first coordinate; independence is asserted only for the reference law. -/
theorem integral_tilted_fiber_ae_condExp (H F : X × Y → ℝ)
    (hH : Continuous H) (hF : Continuous F) :
    (fun p : X × Y => ∫y,F (p.1,y) ∂ν.tilted (fun y => H (p.1,y)))=ᵐ[(μ.prod ν).tilted H]
      ((μ.prod ν).tilted H)[F | (MeasurableSpace.comap Prod.fst inferInstance)] := by
  let ρ := (μ.prod ν).tilted H
  let P : X → ℝ := fun x => ∫y,F (x,y) ∂ν.tilted (fun y => H (x,y))
  have hP : Continuous P := continuous_integral_tilted_fiber ν H F hH hF
  have hρ : IsProbabilityMeasure ρ := isProbabilityMeasure_tilted
    (integrable_continuous (μ.prod ν) ⟨_,hH.rexp⟩)
  have hi : Integrable (fun p : X × Y => P p.1) ρ :=
    integrable_continuous ρ ⟨_,hP.comp continuous_fst⟩
  have hm : MeasurableSpace.comap (Prod.fst : X × Y → X) (inferInstance : MeasurableSpace X) ≤ (inferInstance : MeasurableSpace (X × Y)) :=
    measurable_fst.comap_le
  apply ae_eq_condExp_of_forall_setIntegral_eq hm
    (integrable_continuous ρ ⟨F,hF⟩) (fun _ _ _ => hi.integrableOn)
  · intro s hs _
    obtain ⟨t,ht,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
    have he : Prod.fst ⁻¹' t=t ×ˢ (Set.univ : Set Y) := by ext p;simp
    change (∫p in Prod.fst ⁻¹' t,P p.1 ∂(μ.prod ν).tilted H)=_
    rw [setIntegral_tilted',setIntegral_tilted']
    · simp only [smul_eq_mul,div_mul_eq_mul_div]
      rw [integral_div,integral_div,he]
      congr 1
      have hiP : Integrable (fun p : X × Y => Real.exp (H p)*P p.1) (μ.prod ν) :=
        integrable_continuous (μ.prod ν) ⟨_,hH.rexp.mul (hP.comp continuous_fst)⟩
      have hiF : Integrable (fun p : X × Y => Real.exp (H p)*F p) (μ.prod ν) :=
        integrable_continuous (μ.prod ν) ⟨_,hH.rexp.mul hF⟩
      simp only [ContinuousMap.coe_mk]
      rw [setIntegral_prod _ (s := t) (t := Set.univ) hiP.integrableOn,
        setIntegral_prod _ (s := t) (t := Set.univ) hiF.integrableOn]
      simp only [setIntegral_univ]
      apply setIntegral_congr_fun ht
      intro x _
      dsimp only
      rw [integral_mul_const]
      dsimp only [P]
      rw [integral_tilted]
      simp only [smul_eq_mul,div_mul_eq_mul_div]
      rw [integral_div]
      exact mul_div_cancel₀ _ (integral_exp_pos_compact ν _
        (hH.comp (continuous_const.prodMk continuous_id))).ne'
    · exact measurable_fst ht
    · exact measurable_fst ht
  · exact (hP.measurable.comp (comap_measurable Prod.fst)).stronglyMeasurable.aestronglyMeasurable

end CompactProducts

section Transport
variable {X Y : Type*} [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
  {m₁ : MeasurableSpace X} {m₂ : MeasurableSpace Y}
  {μ : @Measure X mX} {ν : @Measure Y mY} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- A measure-preserving chart transports the characterization of conditional
expectation whenever it respects the specified conditioning sigma-algebras. -/
theorem ae_condExp_of_comp_ae_condExp {e : X → Y}
    (he : @MeasurePreserving X Y mX mY e μ ν) (he' : @MeasurableEmbedding X Y mX mY e)
    (hm₁ : m₁≤mX) (hm₂ : m₂≤mY) (heM : Measurable[m₁,m₂] e)
    {F G : Y → ℝ} (hF : Integrable F ν) (hG : Integrable G ν)
    (hGM : StronglyMeasurable[m₂] G)
    (h : G ∘ e=ᵐ[μ] μ[F ∘ e | m₁]) : G=ᵐ[ν] ν[F | m₂] := by
  let : MeasurableSpace X := mX
  let : MeasurableSpace Y := mY
  apply ae_eq_condExp_of_forall_setIntegral_eq hm₂ hF (fun _ _ _ => hG.integrableOn)
  · intro s hs _
    rw [←he.setIntegral_preimage_emb he' G s,←he.setIntegral_preimage_emb he' F s]
    calc
      _ = ∫x in e ⁻¹' s,μ[F ∘ e | m₁] x ∂μ :=
        setIntegral_congr_ae (he.measurable (hm₂ _ hs)) (h.mono fun _ hx _ => hx)
      _ = _ := setIntegral_condExp hm₁ (he.integrable_comp_of_integrable hF) (heM hs)
  · exact hGM.aestronglyMeasurable

end Transport

end Mettapedia.ProbabilityTheory.ConditionalMoments
