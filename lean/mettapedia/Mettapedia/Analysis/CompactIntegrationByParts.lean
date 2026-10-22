/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Algebra.Indicator

/-!
# Compact integration by parts after zero extension

A differentiable function whose value and derivative vanish on the boundary
of an open set has a differentiable zero extension. Continuous first
derivatives are preserved. Compact support then supplies all integrability
conditions for scalar integration by parts against additive Haar measure.
No second derivative of the zero extension is required.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped Topology ContDiff
namespace Mettapedia.Analysis.CompactIntegrationByParts

lemma hasFDerivAt_indicator_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set E) (f : E → ℝ) (x : E) (hx : f x=0)
    (hd : HasFDerivAt f (0 : E →L[ℝ] ℝ) x) :
    HasFDerivAt (s.indicator f) (0 : E →L[ℝ] ℝ) x := by
  have hs : s.indicator f x=0 := by simp [hx]
  have hf : f =o[𝓝 x] (fun y=>y-x) := by simpa [hx] using hd.isLittleO
  have hg : (s.indicator f)=O[𝓝 x] f := Asymptotics.isBigO_of_le (𝓝 x) (fun y=>by
    by_cases hy : y∈s <;> simp [hy])
  apply HasFDerivAt.of_isLittleO
  simpa [hs] using hg.trans_isLittleO hf


lemma hasFDerivAt_indicator_of_frontier {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set E) (hs : IsOpen s) (f : E → ℝ) (hf : Differentiable ℝ f)
    (hb : ∀x∈frontier s,f x=0 ∧ fderiv ℝ f x=0) (x : E) :
    HasFDerivAt (s.indicator f) (s.indicator (fderiv ℝ f) x) x := by
  classical
  by_cases hx : x∈s
  · rw [indicator_of_mem hx]
    apply (hf x).hasFDerivAt.congr_of_eventuallyEq
    filter_upwards [hs.mem_nhds hx] with y hy
    exact indicator_of_mem hy f
  · rw [indicator_of_notMem hx]
    by_cases hc : x∈closure s
    · have hbnd : x∈frontier s := by simp [frontier,hs.interior_eq,hc,hx]
      obtain ⟨hz,hd⟩:=hb x hbnd
      exact hasFDerivAt_indicator_zero s f x hz (hd ▸ (hf x).hasFDerivAt)
    · apply (hasFDerivAt_const (0:ℝ) x).congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hc] with y hy
      exact indicator_of_notMem (fun hh=>hy (subset_closure hh)) f

lemma contDiff_one_indicator_of_frontier {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set E) (hs : IsOpen s) (f : E → ℝ) (hf : ContDiff ℝ 1 f)
    (hb : ∀x∈frontier s,f x=0 ∧ fderiv ℝ f x=0) :
    ContDiff ℝ 1 (s.indicator f) := by
  refine contDiff_one_iff_hasFDerivAt.mpr ⟨s.indicator (fderiv ℝ f),?_,?_⟩
  · exact continuous_indicator (fun x hx=>(hb x hx).2)
      (hf.continuous_fderiv (by norm_num)).continuousOn
  · exact hasFDerivAt_indicator_of_frontier s hs f (hf.differentiable (by norm_num)) hb


section CompactIBP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [IsAddHaarMeasure (volume : Measure E)]

lemma integral_mul_fderiv_compact (f g : E → ℝ) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hcs : HasCompactSupport f) (b : E) :
    (∫x,f x*fderiv ℝ g x b)=-(∫x,fderiv ℝ f x b*g x) := by
  have hdf : Continuous (fun x=>fderiv ℝ f x b):=by fun_prop
  have hdg : Continuous (fun x=>fderiv ℝ g x b):=by fun_prop
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hdf.mul hg.continuous).integrable_of_hasCompactSupport ((hcs.fderiv_apply ℝ b).mul_right))
    ((hf.continuous.mul hdg).integrable_of_hasCompactSupport (hcs.mul_right))
    ((hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport (hcs.mul_right))
    (fun x _=>(hf.differentiable (by norm_num) x))
    (fun x _=>(hg.differentiable (by norm_num) x))
end CompactIBP



#print axioms contDiff_one_indicator_of_frontier
#print axioms integral_mul_fderiv_compact
end Mettapedia.Analysis.CompactIntegrationByParts
