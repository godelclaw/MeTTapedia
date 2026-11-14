/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.Analysis.LocalizedMinimumResponse
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Coordinate means from averaged linear responses

A coercive bilinear form acts directly on the Bochner mean displacement.
A uniform bound for its averaged linear responses, together with a squared
spatial-weight trace, bounds each coordinate and the product sup norm.
There is no dependence on the number of coordinates, no Gaussian premise
and no inverse-operator construction. Boundary scores and nonlinear Taylor
remainders may both enter the linear-response budget supplied by a caller.
A cutoff-limit lemma preserves a common L1 bound under a fixed measure
and proves integrability of the limiting response by Fatou.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Finset Filter MeasureTheory
open scoped Classical Topology ENNReal
namespace Mettapedia.ProbabilityTheory.WeightedMeanResponse
open LocalConvexity
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace (ι→E)]

lemma coordinate_mean_le (μ : Measure (ι→E)) (b : ι→E)
    (B : (ι→E)→L[ℝ](ι→E)→L[ℝ]ℝ)
    (hi : Integrable (fun X : ι→E=>X-b) μ)
    {γ K W : ℝ} (hγ : 0<γ) (hK : 0≤K) (hW : 0≤W)
    (s : ι→ℝ) (hs : ∀i,0≤s i) (o : ι) (hself : s o=1)
    (htrace : (∑i,(s i)^2)≤W)
    (hgap : ∀A : ι→E,γ*mass (scale s A)≤B A (scale (fun i=>(s i)^2) A))
    (hlinear : ∀C : ι→E,|∫X,B (X-b) C ∂μ|≤K*(∑i,‖C i‖)) :
    ‖(∫X,X-b ∂μ) o‖≤K*Real.sqrt W/γ := by
  let m:=∫X,X-b ∂μ
  have hmean (C : ι→E) : (∫X,B (X-b) C ∂μ)=B m C := (B.flip C).integral_comp_comm hi
  have hforce : γ*mass (scale s m)≤∑i,K*(s i)^2*‖m i‖ := by
    apply (hgap m).trans
    rw [←hmean]
    apply (le_abs_self _).trans
    have hh:=hlinear (scale (fun i=>(s i)^2) m)
    simpa only [scale,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (s _)),mul_sum,mul_assoc] using hh
  have hm:=mass_le_of_weighted_force s (fun _=>K) m hγ hs hforce
  have he : (∑i,(K*s i)^2)=K^2*(∑i,(s i)^2):=by simp only [mul_pow,mul_sum]
  rw [he] at hm
  have hloc : ‖m o‖^2≤mass (scale s m) := by
    have hh:=single_le_sum (fun i (_ : i∈(univ : Finset ι))=>sq_nonneg ‖scale s m i‖) (mem_univ o)
    simpa only [mass,scale,hself,one_smul] using hh
  have hh:=(mul_le_mul_of_nonneg_left hloc (sq_nonneg γ)).trans
    (hm.trans (mul_le_mul_of_nonneg_left htrace (sq_nonneg K)))
  have hsq : (γ*‖m o‖)^2≤(K*Real.sqrt W)^2:=by
    simpa only [mul_pow,Real.sq_sqrt hW] using hh
  have hn:=(sq_le_sq₀ (mul_nonneg hγ.le (norm_nonneg _))
    (mul_nonneg hK (Real.sqrt_nonneg W))).mp hsq
  apply (le_div_iff₀ hγ).mpr
  change ‖m o‖*γ≤K*Real.sqrt W
  simpa only [mul_comm] using hn

lemma mean_norm_le (μ : Measure (ι→E)) (b : ι→E)
    (B : (ι→E)→L[ℝ](ι→E)→L[ℝ]ℝ)
    (hi : Integrable (fun X : ι→E=>X-b) μ)
    {γ K W : ℝ} (hγ : 0<γ) (hK : 0≤K) (hW : 0≤W)
    (s : ι→ι→ℝ) (hs : ∀o i,0≤s o i) (hself : ∀o,s o o=1)
    (htrace : ∀o,(∑i,(s o i)^2)≤W)
    (hgap : ∀o A,γ*mass (scale (s o) A)≤B A (scale (fun i=>(s o i)^2) A))
    (hlinear : ∀C : ι→E,|∫X,B (X-b) C ∂μ|≤K*(∑i,‖C i‖)) :
    ‖∫X,X-b ∂μ‖≤K*Real.sqrt W/γ := by
  apply (pi_norm_le_iff_of_nonneg (div_nonneg (mul_nonneg hK (Real.sqrt_nonneg W)) hγ.le)).mpr
  intro o
  exact coordinate_mean_le μ b B hi hγ hK hW (s o) (hs o) o (hself o) (htrace o) (hgap o) hlinear

/-- Fatou preserves a common L1 response bound under a countably generated
cutoff limit, and proves integrability of the limiting response. No
cutoff-dependent dominating function or change of measure is required. -/
lemma integrable_norm_le_of_tendsto {Ω I G : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup G] (μ : Measure Ω) {L : Filter I} [NeBot L] [IsCountablyGenerated L]
    (f : I→Ω→G) (g : Ω→G) {K : ℝ} (hK : 0≤K)
    (hi : ∀i,Integrable (f i) μ)
    (hlim : ∀ᵐx ∂μ,Tendsto (fun i=>f i x) L (𝓝 (g x)))
    (hbound : ∀i,(∫x,‖f i x‖ ∂μ)≤K) :
    Integrable g μ ∧ (∫x,‖g x‖ ∂μ)≤K := by
  have he : (fun x=>liminf (fun i=>‖f i x‖ₑ) L)=ᵐ[μ](fun x=>‖g x‖ₑ) := by
    filter_upwards [hlim] with x hx
    exact hx.enorm.liminf_eq
  have hf:=lintegral_liminf_le' (u:=L) (fun i=>(hi i).aestronglyMeasurable.enorm)
  have hl : (∫⁻x,‖g x‖ₑ ∂μ)≤liminf (fun i=>∫⁻x,‖f i x‖ₑ ∂μ) L :=
    (lintegral_congr_ae he).symm.le.trans hf
  have hb : (∫⁻x,‖g x‖ₑ ∂μ)≤ENNReal.ofReal K := by
    apply hl.trans
    apply liminf_le_of_frequently_le' (Filter.Frequently.of_forall (fun i=>?_))
    rw [←ofReal_integral_norm_eq_lintegral_enorm (hi i)]
    exact ENNReal.ofReal_le_ofReal (hbound i)
  have hg : Integrable g μ :=
    ⟨aestronglyMeasurable_of_tendsto_ae L (fun i=>(hi i).aestronglyMeasurable) hlim,
      hasFiniteIntegral_iff_enorm.mpr (lt_of_le_of_lt hb ENNReal.ofReal_lt_top)⟩
  refine ⟨hg,?_⟩
  rw [←ofReal_integral_norm_eq_lintegral_enorm hg] at hb
  exact (ENNReal.ofReal_le_ofReal_iff hK).mp hb
end Mettapedia.ProbabilityTheory.WeightedMeanResponse
