/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.ProbabilityTheory.ConditionalMoments
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Variance bounds for log-concave densities

The interval Brascamp–Lieb inequality follows from an explicit antiderivative
of the centered observable. Its weighted flux vanishes at both endpoints;
integration by parts retains the curvature term and requires no assumed
Poisson solver. The result uses the actual normalized mean on a bounded
interval and weights the squared derivative by the inverse curvature.

For a compact one-coordinate marginal, differentiating its exact normalizer
gives the expected Hessian minus the covariance of the scores. Applying the
interval inequality bounds that covariance by the Schur complement. A lower
curvature bound on the fixed parameter slice is preserved without loss.
Iterating exact coordinate integrals gives pointwise Prékopa on finite boxes;
a quadratic auxiliary parameter then yields the dimension-independent variance
bound with a C² gradient majorant, for the actual normalized tilted measure.
Convex smooth penalties and dominated convergence extend the bound to products
of Euclidean balls while retaining the same constant and exact normalizers.

Dimensional induction and conditional covariance are discussed in the appendix
to Carlen, Cordero-Erausquin and Lieb, *Asymmetric covariance estimates of
Brascamp–Lieb type and related inequalities for log-concave measures* (2013).
The interval boundary calculation below is explicit.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace Mettapedia.ProbabilityTheory.LogConcave

private theorem scalar_complete_square {a b c : ℝ} (ha : 0<a) :
    -2*b*c ≤ b^2/a+a*c^2 := by
  have h := sq_nonneg (b+a*c)
  have he := div_mul_cancel₀ (b^2) (ne_of_gt ha)
  apply (mul_le_mul_iff_right₀ ha).mp
  nlinarith only [h,he]

/-- The endpoint-zero antiderivative gives the one-dimensional variance inequality. -/
theorem interval_brascamp_lieb_centered
    (V f : ℝ → ℝ) (hV : ContDiff ℝ 2 V) (hf : ContDiff ℝ 1 f)
    {a b : ℝ} (hab : a≤b)
    (hpos : ∀ x∈Icc a b,0<deriv (deriv V) x)
    (hzero : (∫ x in a..b,f x*Real.exp (-V x))=0) :
    (∫ x in a..b,(f x)^2*Real.exp (-V x)) ≤
      ∫ x in a..b,(deriv f x)^2/deriv (deriv V) x*Real.exp (-V x) := by
  let w : ℝ → ℝ := fun x => Real.exp (-V x)
  let P : ℝ → ℝ := fun x => ∫ t in a..x,f t*w t
  let u : ℝ → ℝ := fun x => Real.exp (V x)*P x
  have hV1 : ContDiff ℝ 1 (deriv V) := hV.deriv'
  have hVc : Continuous V := hV.continuous
  have hfc : Continuous f := hf.continuous
  have hv : Continuous (deriv V) := hV1.continuous
  have hvv : Continuous (deriv (deriv V)) := hV1.continuous_deriv (by norm_num)
  have hff : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have hw : Continuous w := hVc.neg.rexp
  have hP (x : ℝ) : HasDerivAt P (f x*w x) x :=
    intervalIntegral.integral_hasDerivAt_right ((hfc.mul hw).intervalIntegrable a x)
      ((hfc.mul hw).stronglyMeasurableAtFilter volume (𝓝 x)) (hfc.mul hw).continuousAt
  have hPc : Continuous P := continuous_iff_continuousAt.mpr (fun x => (hP x).continuousAt)
  have hu : Continuous u := hVc.rexp.mul hPc
  have hu' (x : ℝ) : HasDerivAt u (f x+deriv V x*u x) x := by
    have hh := ((hV.differentiable (by norm_num) x).hasDerivAt.exp).mul (hP x)
    convert! hh using 1
    dsimp only [u,w,Pi.mul_apply]
    have he : Real.exp (V x)*Real.exp (-V x)=1 := by rw [←Real.exp_add];simp
    have he' := congrArg (fun t : ℝ => f x*t) he
    nlinarith only [he']
  have hw' (x : ℝ) : HasDerivAt w (-deriv V x*w x) x := by
    simpa only [w,Pi.neg_apply,neg_mul,mul_neg,mul_comm] using ((hV.differentiable (by norm_num) x).hasDerivAt.neg.exp :
      HasDerivAt (fun x => Real.exp (-V x)) (Real.exp (-V x)*(-deriv V x)) x)
  have hf' (x : ℝ) : HasDerivAt f (deriv f x) x := (hf.differentiable (by norm_num) x).hasDerivAt
  have hv' (x : ℝ) : HasDerivAt (deriv V) (deriv (deriv V) x) x :=
    (hV1.differentiable (by norm_num) x).hasDerivAt
  have hua : u a=0 := by simp [u,P]
  have hub : u b=0 := by simp only [u,P,w,hzero,mul_zero]
  have hflux (x : ℝ) : HasDerivAt (fun x => u x*w x) (f x*w x) x := by
    convert! (hu' x).mul (hw' x) using 1
    ring
  have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x (_ : x∈uIcc a b) => hf' x)
    (fun x (_ : x∈uIcc a b) => hflux x)
    (hff.intervalIntegrable a b) ((hfc.mul hw).intervalIntegrable a b)
  have hA : (∫ x in a..b,(f x)^2*w x)=-(∫ x in a..b,deriv f x*u x*w x) := by
    simpa only [hua,hub,mul_zero,zero_mul,sub_zero,zero_sub,pow_two,mul_assoc] using hIBP
  have henergy (x : ℝ) : HasDerivAt (fun x => deriv V x*(u x)^2*w x)
      ((deriv (deriv V) x*(u x)^2+2*deriv V x*u x*f x+(deriv V x)^2*(u x)^2)*w x) x := by
    convert! ((hv' x).mul ((hu' x).pow 2)).mul (hw' x) using 1
    simp only [Pi.pow_apply,Pi.mul_apply]
    ring
  have henergyint : (∫ x in a..b,
      (deriv (deriv V) x*(u x)^2+2*deriv V x*u x*f x+(deriv V x)^2*(u x)^2)*w x)=0 := by
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x (_ : x∈uIcc a b) => henergy x)
      (((hvv.mul (hu.pow 2)).add (((continuous_const.mul hv).mul hu).mul hfc)).add
        ((hv.pow 2).mul (hu.pow 2)) |>.mul hw |>.intervalIntegrable a b)
    simpa only [hua,hub,zero_pow (by decide : 2≠0),mul_zero,zero_mul,sub_self] using hh
  have hnonneg : 0≤∫ x in a..b,(f x+deriv V x*u x)^2*w x := by
    apply intervalIntegral.integral_nonneg hab
    intro x hx
    exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hcurv : (∫ x in a..b,deriv (deriv V) x*(u x)^2*w x) ≤
      ∫ x in a..b,(f x)^2*w x := by
    have he : (∫ x in a..b,(f x+deriv V x*u x)^2*w x)=
        (∫ x in a..b,(f x)^2*w x)-
          (∫ x in a..b,deriv (deriv V) x*(u x)^2*w x) := by
      calc
        _ = ∫ x in a..b,((f x)^2*w x-deriv (deriv V) x*(u x)^2*w x)+
            (deriv (deriv V) x*(u x)^2+2*deriv V x*u x*f x+(deriv V x)^2*(u x)^2)*w x := by
          apply intervalIntegral.integral_congr
          intro x hx
          ring
        _ = _ := by
          rw [intervalIntegral.integral_add,intervalIntegral.integral_sub,henergyint,add_zero]
          all_goals
            apply Continuous.intervalIntegrable
            fun_prop
    linarith only [he,hnonneg]
  have hbcont : ContinuousOn (fun x => (deriv f x)^2/deriv (deriv V) x*w x) (Icc a b) := by
    exact ((hff.pow 2).continuousOn.div hvv.continuousOn (fun x hx => ne_of_gt (hpos x hx))).mul hw.continuousOn
  have hbound : (∫ x in a..b,(-2)*deriv f x*u x*w x) ≤
      ∫ x in a..b,((deriv f x)^2/deriv (deriv V) x+deriv (deriv V) x*(u x)^2)*w x := by
    apply intervalIntegral.integral_mono_on (μ := volume) hab
    · exact (((continuous_const.mul hff).mul hu).mul hw).intervalIntegrable a b
    · have hc : ContinuousOn (fun x => ((deriv f x)^2/deriv (deriv V) x+deriv (deriv V) x*(u x)^2)*w x) (Icc a b) := by
        intro x hx
        have hq : ContinuousAt (fun y => (deriv f y)^2/deriv (deriv V) y) x :=
          (hff.continuousAt.pow 2).div hvv.continuousAt (ne_of_gt (hpos x hx))
        exact ((hq.add (hvv.continuousAt.mul (hu.continuousAt.pow 2))).mul hw.continuousAt).continuousWithinAt
      exact hc.intervalIntegrable_of_Icc hab
    · intro x hx
      exact mul_le_mul_of_nonneg_right (scalar_complete_square (hpos x hx)) (Real.exp_pos (-V x)).le
  have hb : -2*(∫ x in a..b,deriv f x*u x*w x) ≤
      (∫ x in a..b,(deriv f x)^2/deriv (deriv V) x*w x)+
        (∫ x in a..b,deriv (deriv V) x*(u x)^2*w x) := by
    convert hbound using 1
    · rw [←intervalIntegral.integral_const_mul]
      congr 1;ext x;ring
    · have hh := intervalIntegral.integral_add (μ := volume) (hbcont.intervalIntegrable_of_Icc hab)
        (((hvv.mul (hu.pow 2)).mul hw).intervalIntegrable a b)
      simpa only [Pi.mul_apply,Pi.pow_apply,add_mul] using hh.symm
  change (∫ x in a..b,(f x)^2*w x)≤_
  linarith only [hA,hcurv,hb]

theorem interval_brascamp_lieb
    (V f : ℝ → ℝ) (hV : ContDiff ℝ 2 V) (hf : ContDiff ℝ 1 f)
    {a b : ℝ} (hab : a<b)
    (hpos : ∀ x∈Icc a b,0<deriv (deriv V) x) :
    (∫ x in a..b,(f x-(∫ y in a..b,f y*Real.exp (-V y))/(∫ y in a..b,Real.exp (-V y)))^2*
      Real.exp (-V x)) ≤
      ∫ x in a..b,(deriv f x)^2/deriv (deriv V) x*Real.exp (-V x) := by
  let Z := ∫ x in a..b,Real.exp (-V x)
  let m := (∫ x in a..b,f x*Real.exp (-V x))/Z
  have hw : Continuous (fun x => Real.exp (-V x)) := hV.continuous.neg.rexp
  have hZ : 0<Z := by
    apply intervalIntegral.integral_pos hab
    · exact hw.continuousOn
    · intro x hx
      exact (Real.exp_pos _).le
    · exact ⟨a,⟨le_rfl,hab.le⟩,Real.exp_pos _⟩
  have hm : (∫ x in a..b,(f x-m)*Real.exp (-V x))=0 := by
    simp_rw [sub_mul]
    rw [intervalIntegral.integral_sub (f := fun x => f x*Real.exp (-V x))
      (g := fun x => m*Real.exp (-V x)) ((hf.continuous.mul hw).intervalIntegrable a b)
      ((continuous_const.mul hw).intervalIntegrable a b),intervalIntegral.integral_const_mul]
    change (∫ x in a..b,f x*Real.exp (-V x))-((∫ x in a..b,f x*Real.exp (-V x))/Z)*Z=0
    rw [div_mul_cancel₀ _ hZ.ne',sub_self]
  simpa only [deriv_sub_const] using
    interval_brascamp_lieb_centered V (fun x => f x-m) hV (hf.sub contDiff_const) hab.le hpos hm

/-! ## Differentiating exact compact marginals -/

section FiniteDimensionalCalculus

open ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
  [MeasureSpace T] [BorelSpace T] [SecondCountableTopology T]
  [IsLocallyFiniteMeasure (volume : Measure T)]

omit [CompleteSpace F] in
theorem hasFDerivAt_integral_compact
    (f : E × T → F) (hf : ContDiff ℝ 1 f) (x : E) {s : Set T} (hs : IsCompact s) :
    HasFDerivAt (fun x => ∫ t in s,f (x,t))
      (∫ t in s,(fderiv ℝ f (x,t)).comp (inl ℝ E T)) x := by
  let D : E × T → E →L[ℝ] F := fun p => (fderiv ℝ f p).comp (inl ℝ E T)
  have hdc : Continuous D := by
    have h := hf.continuous_fderiv (by norm_num)
    fun_prop
  obtain ⟨U,hU,hUx⟩ := exists_compact_mem_nhds x
  obtain ⟨C,hC⟩ := (hU.prod hs).exists_bound_of_continuousOn hdc.continuousOn
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := fun x t => D (x,t))
    (bound := fun _ => C) hUx
  · exact Eventually.of_forall fun y =>
      (hf.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact (hf.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hs
  · exact (hdc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hs.measurableSet] with t ht y hy
    exact hC (y,t) ⟨hy,ht⟩
  · exact integrableOn_const hs.measure_ne_top
  · apply Eventually.of_forall
    intro t y hy
    have hp : HasFDerivAt (fun z : E => (z,t)) (inl ℝ E T) y := by
      convert! (hasFDerivAt_id (𝕜 := ℝ) y).prodMk (hasFDerivAt_const t y) using 1
    exact (hf.differentiable (by norm_num) (y,t)).hasFDerivAt.comp y hp

omit [CompleteSpace F] in
theorem contDiff_one_integral_compact
    (f : E × T → F) (hf : ContDiff ℝ 1 f) {s : Set T} (hs : IsCompact s) :
    ContDiff ℝ 1 (fun x => ∫ t in s,f (x,t)) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x => (hasFDerivAt_integral_compact f hf x hs).differentiableAt,?_⟩
  have he : fderiv ℝ (fun x => ∫ t in s,f (x,t))=
      fun x => ∫ t in s,(fderiv ℝ f (x,t)).comp (inl ℝ E T) :=
    funext fun x => (hasFDerivAt_integral_compact f hf x hs).fderiv
  rw [he]
  apply continuous_parametric_integral_of_continuous (s := s) _ hs
  have h := hf.continuous_fderiv (by norm_num)
  fun_prop

omit [CompleteSpace F] in
theorem contDiff_two_integral_compact
    (f : E × T → F) (hf : ContDiff ℝ 2 f) {s : Set T} (hs : IsCompact s) :
    ContDiff ℝ 2 (fun x => ∫ t in s,f (x,t)) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  rw [show (2:ℕ∞ω)=1+1 by rfl,contDiff_succ_iff_fderiv]
  refine ⟨fun x => (hasFDerivAt_integral_compact f hf1 x hs).differentiableAt,?_,?_⟩
  · norm_num
  · have he : fderiv ℝ (fun x => ∫ t in s,f (x,t))=
        fun x => ∫ t in s,(fderiv ℝ f (x,t)).comp (inl ℝ E T) :=
      funext fun x => (hasFDerivAt_integral_compact f hf1 x hs).fderiv
    rw [he]
    apply contDiff_one_integral_compact (F := E →L[ℝ] F)
      (fun p : E × T => (fderiv ℝ f p).comp (inl ℝ E T)) _ hs
    have h : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
    fun_prop

/-! ## Hessians of logarithmic marginals -/

omit [FiniteDimensional ℝ E] in
lemma fderiv_directional (f : E → ℝ) (hf : ContDiff ℝ 2 f) (x u v : E) :
    fderiv ℝ (fun y => fderiv ℝ f y v) x u = fderiv ℝ (fderiv ℝ f) x u v := by
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  rw [fderiv_clm_apply (hd.differentiable (by norm_num) x)
    (differentiableAt_const _)]
  simp

lemma fderiv_integral_compact_apply (f : E × T → ℝ) (hf : ContDiff ℝ 1 f)
    (x u : E) {s : Set T} (hs : IsCompact s) :
    fderiv ℝ (fun y => ∫ t in s,f (y,t)) x u = ∫ t in s,fderiv ℝ f (x,t) (u,0) := by
  rw [(hasFDerivAt_integral_compact f hf x hs).fderiv,integral_apply]
  · rfl
  · apply ContinuousOn.integrableOn_compact hs
    have h := hf.continuous_fderiv (by norm_num)
    fun_prop

lemma hessian_integral_compact_apply (f : E × T → ℝ) (hf : ContDiff ℝ 2 f)
    (x u v : E) {s : Set T} (hs : IsCompact s) :
    fderiv ℝ (fderiv ℝ (fun y => ∫ t in s,f (y,t))) x u v =
      ∫ t in s,fderiv ℝ (fderiv ℝ f) (x,t) (u,0) (v,0) := by
  rw [← fderiv_directional _ (contDiff_two_integral_compact f hf hs)]
  have he : (fun y => fderiv ℝ (fun y => ∫ t in s,f (y,t)) y v) =
      fun y => ∫ t in s,fderiv ℝ f (y,t) (v,0) := by
    funext y
    exact fderiv_integral_compact_apply f (hf.of_le (by norm_num)) y v hs
  rw [he]
  have hd : ContDiff ℝ 1 (fun p : E × T => fderiv ℝ f p (v,0)) := by
    have h : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
    fun_prop
  rw [fderiv_integral_compact_apply _ hd x u hs]
  congr 1
  funext t
  exact fderiv_directional f hf (x,t) (u,0) (v,0)

omit [FiniteDimensional ℝ E] in
lemma hessian_neg_log (f : E → ℝ) (hf : ContDiff ℝ 2 f) (hpos : ∀ x,0<f x) (x u v : E) :
    fderiv ℝ (fderiv ℝ (fun y => -Real.log (f y))) x u v =
      fderiv ℝ f x u*fderiv ℝ f x v/(f x)^2 -
        fderiv ℝ (fderiv ℝ f) x u v/f x := by
  have hc : ContDiff ℝ 2 (fun y => -Real.log (f y)) := (hf.log (fun y => (hpos y).ne')).neg
  rw [←fderiv_directional _ hc]
  have he : (fun y => fderiv ℝ (fun y => -Real.log (f y)) y v) =
      fun y => -(fderiv ℝ f y v)/f y := by
    funext y
    rw [fderiv_fun_neg,
      fderiv.log (hf.differentiable (by norm_num) y) (hpos y).ne']
    simp [div_eq_mul_inv,mul_comm]
  rw [he]
  have hd : HasFDerivAt (fun y => fderiv ℝ f y v)
      ((fderiv ℝ (fderiv ℝ f) x).flip v) x := by
    have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
    convert! ((hd.differentiable (by norm_num) x).hasFDerivAt.clm_apply
      (hasFDerivAt_const v x)) using 1
    simp
  have hi := (hasDerivAt_inv (hpos x).ne').comp_hasFDerivAt x
    (hf.differentiable (by norm_num) x).hasFDerivAt
  have hprod := hd.neg.mul hi
  have hh := congrArg (fun L : E →L[ℝ] ℝ => L u) hprod.fderiv
  change (fderiv ℝ (fun y => -(fderiv ℝ f y v) * (f y)⁻¹) x) u = _ at hh
  simp only [div_eq_mul_inv]
  rw [hh]
  simp only [add_apply,smul_apply,
    neg_apply,ContinuousLinearMap.flip_apply,smul_eq_mul,Pi.neg_apply,
    Function.comp_apply]
  field_simp [(hpos x).ne']
  ring

omit [FiniteDimensional ℝ E] in
lemma hessian_exp_neg (f : E → ℝ) (hf : ContDiff ℝ 2 f) (x u v : E) :
    fderiv ℝ (fderiv ℝ (fun y => Real.exp (-f y))) x u v =
      (fderiv ℝ f x u*fderiv ℝ f x v-fderiv ℝ (fderiv ℝ f) x u v)*Real.exp (-f x) := by
  have hc : ContDiff ℝ 2 (fun y => Real.exp (-f y)) := hf.neg.exp
  rw [←fderiv_directional _ hc]
  have he : (fun y => fderiv ℝ (fun y => Real.exp (-f y)) y v) =
      fun y => Real.exp (-f y)*(-fderiv ℝ f y v) := by
    funext y
    have hh := ((hf.differentiable (by norm_num) y).hasFDerivAt.neg.exp).fderiv
    have hh' := congrArg (fun L : E →L[ℝ] ℝ => L v) hh
    simpa only [Pi.neg_apply,smul_apply,neg_apply,smul_eq_mul] using hh'
  rw [he]
  have hdc : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hd : HasFDerivAt (fun y => fderiv ℝ f y v)
      ((fderiv ℝ (fderiv ℝ f) x).flip v) x := by
    convert! ((hdc.differentiable (by norm_num) x).hasFDerivAt.clm_apply
      (hasFDerivAt_const v x)) using 1
    simp
  have hh := congrArg (fun L : E →L[ℝ] ℝ => L u)
    (((hf.differentiable (by norm_num) x).hasFDerivAt.neg.exp).mul hd.neg).fderiv
  change (fderiv ℝ (fun y => Real.exp (-f y) * -(fderiv ℝ f y) v) x) u = _ at hh
  rw [hh]
  simp only [add_apply,smul_apply,
    neg_apply,ContinuousLinearMap.flip_apply,smul_eq_mul,Pi.neg_apply]
  ring

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma compact_partition_pos (H : E × ℝ → ℝ) (hH : Continuous H)
    {a b : ℝ} (hab : a<b) (x : E) : 0<∫ t in Icc a b,Real.exp (-H (x,t)) := by
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hab.le]
  apply intervalIntegral.integral_pos hab
  · fun_prop
  · intro t ht
    exact (Real.exp_pos _).le
  · exact ⟨a,⟨le_rfl,hab.le⟩,Real.exp_pos _⟩

lemma compact_log_marginal_contDiff (H : E × ℝ → ℝ) (hH : ContDiff ℝ 2 H)
    {a b : ℝ} (hab : a<b) :
    ContDiff ℝ 2 (fun x => -Real.log (∫ t in Icc a b,Real.exp (-H (x,t)))) := by
  exact ((contDiff_two_integral_compact _ hH.neg.exp isCompact_Icc).log
    (fun x => (compact_partition_pos H hH.continuous hab x).ne')).neg

/-- Exact mixed Hessian of a normalized logarithmic marginal. -/
lemma hessian_log_integral_compact (H : E × T → ℝ) (hH : ContDiff ℝ 2 H)
    {s : Set T} (hs : IsCompact s)
    (hpos : ∀ x,0<∫ t in s,Real.exp (-H (x,t))) (x u v : E) :
    fderiv ℝ (fderiv ℝ (fun y => -Real.log (∫ t in s,Real.exp (-H (y,t))))) x u v =
      (∫ t in s,fderiv ℝ H (x,t) (u,0)*Real.exp (-H (x,t))) *
        (∫ t in s,fderiv ℝ H (x,t) (v,0)*Real.exp (-H (x,t))) /
        (∫ t in s,Real.exp (-H (x,t)))^2 -
      (∫ t in s,(fderiv ℝ H (x,t) (u,0)*fderiv ℝ H (x,t) (v,0)-
        fderiv ℝ (fderiv ℝ H) (x,t) (u,0) (v,0))*Real.exp (-H (x,t))) /
        (∫ t in s,Real.exp (-H (x,t))) := by
  rw [hessian_neg_log _ (contDiff_two_integral_compact _ hH.neg.exp hs)
    hpos]
  rw [fderiv_integral_compact_apply _ (hH.neg.exp.of_le (by norm_num)) x u hs,
    fderiv_integral_compact_apply _ (hH.neg.exp.of_le (by norm_num)) x v hs,
    hessian_integral_compact_apply _ hH.neg.exp x u v hs]
  simp_rw [fderiv_exp (f := fun p => -H p) (hH.differentiable (by norm_num) _).neg,fderiv_fun_neg,
    smul_apply,neg_apply,smul_eq_mul,
    hessian_exp_neg H hH]
  have he (v : E) : (∫ t in s,Real.exp (-H (x,t))*(-fderiv ℝ H (x,t) (v,0))) =
      -(∫ t in s,fderiv ℝ H (x,t) (v,0)*Real.exp (-H (x,t))) := by
    simp_rw [mul_neg,mul_comm]
    exact integral_neg _
  simp_rw [he]
  simp only [neg_mul_neg,pow_two]

/-- Exact mixed Hessian of a normalized logarithmic marginal. -/
lemma compact_log_marginal_hessian_bilinear (H : E × ℝ → ℝ) (hH : ContDiff ℝ 2 H)
    {a b : ℝ} (hab : a<b) (x u v : E) :
    fderiv ℝ (fderiv ℝ (fun y => -Real.log (∫ t in Icc a b,Real.exp (-H (y,t))))) x u v =
      (∫ t in Icc a b,fderiv ℝ H (x,t) (u,0)*Real.exp (-H (x,t))) *
        (∫ t in Icc a b,fderiv ℝ H (x,t) (v,0)*Real.exp (-H (x,t))) /
        (∫ t in Icc a b,Real.exp (-H (x,t)))^2 -
      (∫ t in Icc a b,(fderiv ℝ H (x,t) (u,0)*fderiv ℝ H (x,t) (v,0)-
        fderiv ℝ (fderiv ℝ H) (x,t) (u,0) (v,0))*Real.exp (-H (x,t))) /
        (∫ t in Icc a b,Real.exp (-H (x,t))) :=
  hessian_log_integral_compact H hH isCompact_Icc (compact_partition_pos H hH.continuous hab) x u v

lemma compact_log_marginal_hessian (H : E × ℝ → ℝ) (hH : ContDiff ℝ 2 H)
    {a b : ℝ} (hab : a<b) (x u : E) :
    fderiv ℝ (fderiv ℝ (fun y => -Real.log (∫ t in Icc a b,Real.exp (-H (y,t))))) x u u =
      (∫ t in Icc a b,fderiv ℝ H (x,t) (u,0)*Real.exp (-H (x,t)))^2 /
        (∫ t in Icc a b,Real.exp (-H (x,t)))^2 -
      (∫ t in Icc a b,((fderiv ℝ H (x,t) (u,0))^2-
        fderiv ℝ (fderiv ℝ H) (x,t) (u,0) (u,0))*Real.exp (-H (x,t))) /
        (∫ t in Icc a b,Real.exp (-H (x,t))) := by
  simpa only [pow_two] using compact_log_marginal_hessian_bilinear H hH hab x u u

omit [FiniteDimensional ℝ E] in
lemma deriv_slice (H : E × ℝ → ℝ) (hH : ContDiff ℝ 1 H) (x : E) (t : ℝ) :
    deriv (fun y => H (x,y)) t = fderiv ℝ H (x,t) (0,1) := by
  exact ((hH.differentiable (by norm_num) (x,t)).hasFDerivAt.comp_hasDerivAt t
    (HasDerivAt.prodMk (hasDerivAt_const t x) (hasDerivAt_id t))).deriv

omit [FiniteDimensional ℝ E] in
lemma deriv_directional_slice (H : E × ℝ → ℝ) (hH : ContDiff ℝ 2 H)
    (x : E) (v : E × ℝ) (t : ℝ) :
    deriv (fun y => fderiv ℝ H (x,y) v) t = fderiv ℝ (fderiv ℝ H) (x,t) (0,1) v := by
  have hdc : ContDiff ℝ 1 (fderiv ℝ H) := hH.fderiv_right (by norm_num)
  have hc : ContDiff ℝ 1 (fun p => fderiv ℝ H p v) := by fun_prop
  rw [deriv_slice _ hc, fderiv_directional H hH]

/-! ## The one-coordinate Schur lower bound -/

lemma integral_centered_square_compact {T : Type*} [TopologicalSpace T] [T2Space T] [MeasurableSpace T]
    [BorelSpace T] (μ : Measure T) [IsLocallyFiniteMeasure μ] (f w : T → ℝ) (hf : Continuous f) (hw : Continuous w)
    {s : Set T} (hs : IsCompact s) (hZ : (∫ t in s,w t ∂μ) ≠ 0) :
    (∫ t in s,(f t-(∫ y in s,f y*w y ∂μ)/(∫ y in s,w y ∂μ))^2*w t ∂μ) =
      (∫ t in s,(f t)^2*w t ∂μ)-(∫ t in s,f t*w t ∂μ)^2/(∫ t in s,w t ∂μ) := by
  let m := (∫ y in s,f y*w y ∂μ)/(∫ y in s,w y ∂μ)
  have h1 : IntegrableOn (fun t => (f t)^2*w t) s μ :=
    ((hf.pow 2).mul hw).continuousOn.integrableOn_compact hs
  have h2 : IntegrableOn (fun t => 2*m*(f t*w t)) s μ :=
    (continuous_const.mul (hf.mul hw)).continuousOn.integrableOn_compact hs
  have h3 : IntegrableOn (fun t => m^2*w t) s μ :=
    (continuous_const.mul hw).continuousOn.integrableOn_compact hs
  have h12 : IntegrableOn (fun t => (f t)^2*w t-2*m*(f t*w t)) s μ :=
    (((hf.pow 2).mul hw).sub (continuous_const.mul (hf.mul hw))).continuousOn.integrableOn_compact hs
  calc
    _ = ∫ t in s,((f t)^2*w t-2*m*(f t*w t))+m^2*w t ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ (fun t => by dsimp only [m];ring)
    _ = ((∫ t in s,(f t)^2*w t ∂μ)-2*m*(∫ t in s,f t*w t ∂μ))+
        m^2*(∫ t in s,w t ∂μ) := by
      rw [integral_add (μ := μ.restrict s)
        (f := fun t => (f t)^2*w t-2*m*(f t*w t))
        (g := fun t => m^2*w t) h12 h3,integral_sub h1 h2,
        integral_const_mul,integral_const_mul]
    _ = _ := by dsimp only [m];field_simp [hZ];ring

lemma integral_centered_square (f w : ℝ → ℝ) (hf : Continuous f) (hw : Continuous w)
    (a b : ℝ) (hZ : (∫ t in Icc a b,w t) ≠ 0) :
    (∫ t in Icc a b,(f t-(∫ s in Icc a b,f s*w s)/(∫ s in Icc a b,w s))^2*w t) =
      (∫ t in Icc a b,(f t)^2*w t)-(∫ t in Icc a b,f t*w t)^2/(∫ t in Icc a b,w t) :=
  integral_centered_square_compact volume f w hf hw isCompact_Icc hZ

omit [FiniteDimensional ℝ E] in
lemma deriv_deriv_slice (H : E × ℝ → ℝ) (hH : ContDiff ℝ 2 H) (x : E) (t : ℝ) :
    deriv (deriv (fun s => H (x,s))) t =
      fderiv ℝ (fderiv ℝ H) (x,t) (0,1) (0,1) := by
  have he : deriv (fun s => H (x,s)) = fun s => fderiv ℝ H (x,s) (0,1) := by
    funext s
    exact deriv_slice H (hH.of_le (by norm_num)) x s
  rw [he,deriv_directional_slice H hH]

lemma compact_log_marginal_hessian_lower (H : E × ℝ → ℝ) (hH : ContDiff ℝ 2 H)
    {a b : ℝ} (hab : a<b) (x u : E)
    (hpos : ∀ t∈Icc a b,0<fderiv ℝ (fderiv ℝ H) (x,t) (0,1) (0,1)) :
    (∫ t in Icc a b,
      (fderiv ℝ (fderiv ℝ H) (x,t) (u,0) (u,0)-
        (fderiv ℝ (fderiv ℝ H) (x,t) (0,1) (u,0))^2 /
          fderiv ℝ (fderiv ℝ H) (x,t) (0,1) (0,1))*Real.exp (-H (x,t))) /
      (∫ t in Icc a b,Real.exp (-H (x,t))) ≤
    fderiv ℝ (fderiv ℝ (fun y => -Real.log (∫ t in Icc a b,Real.exp (-H (y,t))))) x u u := by
  let V : ℝ → ℝ := fun t => H (x,t)
  let f : ℝ → ℝ := fun t => fderiv ℝ H (x,t) (u,0)
  let w : ℝ → ℝ := fun t => Real.exp (-H (x,t))
  let Z := ∫ t in Icc a b,w t
  have hV : ContDiff ℝ 2 V := hH.comp (contDiff_const.prodMk contDiff_id)
  have hf : ContDiff ℝ 1 f := by
    have hd : ContDiff ℝ 1 (fderiv ℝ H) := hH.fderiv_right (by norm_num)
    fun_prop
  have hw : Continuous w := hV.continuous.neg.rexp
  have hZ : 0<Z := compact_partition_pos H hH.continuous hab x
  have hp : ∀ t∈Icc a b,0<deriv (deriv V) t := by
    intro t ht
    simpa only [V,deriv_deriv_slice H hH] using hpos t ht
  have hBL := interval_brascamp_lieb V f hV hf hab hp
  have hi (g : ℝ → ℝ) : (∫ t in a..b,g t)=∫ t in Icc a b,g t := by
    rw [intervalIntegral.integral_of_le hab.le,integral_Icc_eq_integral_Ioc]
  simp_rw [hi] at hBL
  rw [integral_centered_square f w hf.continuous hw a b hZ.ne'] at hBL
  have hder (t : ℝ) : deriv f t = fderiv ℝ (fderiv ℝ H) (x,t) (0,1) (u,0) :=
    deriv_directional_slice H hH x (u,0) t
  have hder2 (t : ℝ) : deriv (deriv V) t = fderiv ℝ (fderiv ℝ H) (x,t) (0,1) (0,1) :=
    deriv_deriv_slice H hH x t
  simp_rw [hder,hder2] at hBL
  have hc : Continuous (fun t => fderiv ℝ (fderiv ℝ H) (x,t) (u,0) (u,0)) := by
    have hd : Continuous (fderiv ℝ (fderiv ℝ H)) :=
      (hH.fderiv_right (by norm_num : (1:ℕ∞ω)+1≤2)).continuous_fderiv (by norm_num)
    fun_prop
  have hmix : Continuous (fun t => fderiv ℝ (fderiv ℝ H) (x,t) (0,1) (u,0)) := by
    have hd : Continuous (fderiv ℝ (fderiv ℝ H)) :=
      (hH.fderiv_right (by norm_num : (1:ℕ∞ω)+1≤2)).continuous_fderiv (by norm_num)
    fun_prop
  have hss : Continuous (fun t => fderiv ℝ (fderiv ℝ H) (x,t) (0,1) (0,1)) := by
    have hd : Continuous (fderiv ℝ (fderiv ℝ H)) :=
      (hH.fderiv_right (by norm_num : (1:ℕ∞ω)+1≤2)).continuous_fderiv (by norm_num)
    fun_prop
  have hq : IntegrableOn (fun t =>
      (fderiv ℝ (fderiv ℝ H) (x,t) (0,1) (u,0))^2 /
        fderiv ℝ (fderiv ℝ H) (x,t) (0,1) (0,1)*w t) (Icc a b) :=
    (((hmix.pow 2).continuousOn.div hss.continuousOn (fun t ht => (hpos t ht).ne')).mul
      hw.continuousOn).integrableOn_compact isCompact_Icc
  have hh : IntegrableOn (fun t => fderiv ℝ (fderiv ℝ H) (x,t) (u,0) (u,0)*w t) (Icc a b) :=
    (hc.mul hw).continuousOn.integrableOn_compact isCompact_Icc
  have hff : IntegrableOn (fun t => (f t)^2*w t) (Icc a b) :=
    ((hf.continuous.pow 2).mul hw).continuousOn.integrableOn_compact isCompact_Icc
  rw [compact_log_marginal_hessian H hH hab x u]
  simp_rw [sub_mul]
  rw [integral_sub hh hq,integral_sub hff hh]
  have halg (A B C D z : ℝ) (hz : 0<z) (hv : B-C^2/z≤D) :
      (A-D)/z≤C^2/z^2-(B-A)/z := by
    have hd := div_le_div_of_nonneg_right hv hz.le
    have he : C^2/z^2-(B-A)/z=A/z-(B-C^2/z)/z := by
      field_simp [hz.ne']
      ring
    rw [he,sub_div]
    exact sub_le_sub_left hd _
  exact halg _ _ _ _ Z hZ hBL

omit [FiniteDimensional ℝ E] in
lemma bilinear_schur_value (B : E →L[ℝ] E →L[ℝ] ℝ) (u v : E)
    (hs : B u v=B v u) (hp : B v v≠0) :
    B (u+(-B v u/B v v) • v) (u+(-B v u/B v v) • v)=
      B u u-(B v u)^2/B v v := by
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
  rw [hs]
  field_simp [hp]
  ring

omit [FiniteDimensional ℝ E] in
lemma continuous_hessian (H : E → ℝ) (hH : ContDiff ℝ 2 H) :
    Continuous (fderiv ℝ (fderiv ℝ H)) :=
  (hH.fderiv_right (by norm_num : (1:ℕ∞ω)+1≤2)).continuous_fderiv (by norm_num)

/-- A common lower bound for the full directional quadratic forms survives
integration of the last coordinate, with exactly the same constant. -/
lemma compact_log_marginal_hessian_ge (H : E × ℝ → ℝ) (hH : ContDiff ℝ 2 H)
    {a b : ℝ} (hab : a<b) (x u : E) (L : ℝ)
    (hpos : ∀ t∈Icc a b,0<fderiv ℝ (fderiv ℝ H) (x,t) (0,1) (0,1))
    (hbound : ∀ t∈Icc a b,∀ z : ℝ,
      L≤fderiv ℝ (fderiv ℝ H) (x,t) (u,z) (u,z)) :
    L≤fderiv ℝ (fderiv ℝ (fun y => -Real.log (∫ t in Icc a b,Real.exp (-H (y,t))))) x u u := by
  let B (t : ℝ) := fderiv ℝ (fderiv ℝ H) (x,t)
  let w (t : ℝ) := Real.exp (-H (x,t))
  let q (t : ℝ) := B t (u,0) (u,0)-(B t (0,1) (u,0))^2/B t (0,1) (0,1)
  have hq (t : ℝ) (ht : t∈Icc a b) : L≤q t := by
    have hs : B t (u,0) (0,1)=B t (0,1) (u,0) :=
      (hH.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq _ _
    have he := bilinear_schur_value (B t) (u,0) (0,1) hs (hpos t ht).ne'
    have he' : B t (u,-B t (0,1) (u,0)/B t (0,1) (0,1))
        (u,-B t (0,1) (u,0)/B t (0,1) (0,1))=q t := by
      simpa only [Prod.smul_mk,Prod.mk_add_mk,smul_zero,smul_eq_mul,
        add_zero,zero_add,mul_one,q] using he
    rw [←he']
    exact hbound t ht _
  have hw : Continuous w := by dsimp only [w];fun_prop
  have hc (v w : E × ℝ) : Continuous (fun t => B t v w) := by
    have h := continuous_hessian H hH
    dsimp only [B]
    fun_prop
  have hqc : ContinuousOn q (Icc a b) := by
    exact (hc (u,0) (u,0)).continuousOn.sub
      (((hc (0,1) (u,0)).pow 2).continuousOn.div (hc (0,1) (0,1)).continuousOn
        (fun t ht => (hpos t ht).ne'))
  have hI : (∫ t in Icc a b,L*w t)≤∫ t in Icc a b,q t*w t := by
    apply setIntegral_mono_on
      ((continuous_const.mul hw).continuousOn.integrableOn_compact isCompact_Icc)
      ((hqc.mul hw.continuousOn).integrableOn_compact isCompact_Icc) measurableSet_Icc
    intro t ht
    exact mul_le_mul_of_nonneg_right (hq t ht) (Real.exp_pos _).le
  rw [integral_const_mul] at hI
  have hZ := compact_partition_pos H hH.continuous hab x
  have hmean : L≤(∫ t in Icc a b,q t*w t)/(∫ t in Icc a b,w t) :=
    (le_div_iff₀ hZ).mpr hI
  exact hmean.trans (compact_log_marginal_hessian_lower H hH hab x u hpos)

/-- Positive semidefiniteness is needed only at the fixed external parameter. -/
theorem compact_log_marginal_hessian_nonneg
    (H : E × ℝ → ℝ) (hH : ContDiff ℝ 2 H) {a b : ℝ} (hab : a<b) (x : E)
    (hpos : ∀ t∈Icc a b,0<fderiv ℝ (fderiv ℝ H) (x,t) (0,1) (0,1))
    (hfull : ∀ t∈Icc a b,∀ v : E × ℝ,0≤fderiv ℝ (fderiv ℝ H) (x,t) v v)
    (u : E) :
    0≤fderiv ℝ (fderiv ℝ (fun y => -Real.log (∫ t in Icc a b,Real.exp (-H (y,t))))) x u u :=
  compact_log_marginal_hessian_ge H hH hab x u 0 hpos (fun t ht z => hfull t ht (u,z))

/-- Integrating a real coordinate preserves the same strong curvature constant. -/
theorem compact_log_marginal_hessian_coercive
    (H : E × ℝ → ℝ) (hH : ContDiff ℝ 2 H) {a b : ℝ} (hab : a<b) (x : E)
    {c : ℝ} (hc : 0<c)
    (hfull : ∀ t∈Icc a b,∀ v : E,∀ z : ℝ,
      c*(‖v‖^2+z^2)≤fderiv ℝ (fderiv ℝ H) (x,t) (v,z) (v,z)) (u : E) :
    c*‖u‖^2≤fderiv ℝ (fderiv ℝ (fun y => -Real.log (∫ t in Icc a b,Real.exp (-H (y,t))))) x u u := by
  apply compact_log_marginal_hessian_ge H hH hab x u (c*‖u‖^2)
  · intro t ht
    have h := hfull t ht 0 1
    simp only [norm_zero,zero_pow (by decide : 2≠0),one_pow,zero_add,mul_one] at h
    exact hc.trans_le h
  · intro t ht z
    exact (by nlinarith [mul_nonneg hc.le (sq_nonneg z)] : c*‖u‖^2≤c*(‖u‖^2+z^2)).trans
      (hfull t ht u z)

/-! ## Pointwise Prékopa on finite product boxes -/

omit [FiniteDimensional ℝ E] [CompleteSpace F] in
lemma fderiv_comp_linear_apply (f : F → ℝ) (hf : ContDiff ℝ 1 f)
    (A : E →L[ℝ] F) (x u : E) :
    fderiv ℝ (fun y => f (A y)) x u=fderiv ℝ f (A x) (A u) := by
  have h := ((hf.differentiable (by norm_num) (A x)).hasFDerivAt.comp x A.hasFDerivAt).fderiv
  exact congrArg (fun L : E →L[ℝ] ℝ => L u) h

omit [FiniteDimensional ℝ E] [CompleteSpace F] in
lemma hessian_comp_linear_apply (f : F → ℝ) (hf : ContDiff ℝ 2 f)
    (A : E →L[ℝ] F) (x u v : E) :
    fderiv ℝ (fderiv ℝ (fun y => f (A y))) x u v=
      fderiv ℝ (fderiv ℝ f) (A x) (A u) (A v) := by
  have hc : ContDiff ℝ 2 (fun y => f (A y)) := hf.comp A.contDiff
  rw [←fderiv_directional _ hc]
  have he : (fun y => fderiv ℝ (fun z => f (A z)) y v)=
      fun y => fderiv ℝ f (A y) (A v) := by
    funext y
    exact fderiv_comp_linear_apply f (hf.of_le (by norm_num)) A y v
  rw [he]
  have hd : ContDiff ℝ 1 (fun z => fderiv ℝ f z (A v)) := by
    have h : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
    fun_prop
  rw [fderiv_comp_linear_apply _ hd A x u,fderiv_directional f hf]

private def prependCoordinate (n : ℕ) :
    ((E × (Fin n → ℝ)) × ℝ) →L[ℝ] (E × (Fin (n+1) → ℝ)) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => (p.1.1,Fin.cons p.2 p.1.2)
    map_add' := by
      intro p q
      apply Prod.ext
      · rfl
      · funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    map_smul' := by
      intro r p
      apply Prod.ext
      · rfl
      · funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> rfl }

@[simp] private lemma prependCoordinate_apply (n : ℕ) (p : E × (Fin n → ℝ)) (s : ℝ) :
    prependCoordinate (E := E) n (p,s)=(p.1,Fin.cons s p.2) := rfl

private def iteratedLogMarginal : (n : ℕ) → (Fin n → ℝ) → (Fin n → ℝ) →
    (E × (Fin n → ℝ) → ℝ) → E → ℝ
  | 0,_,_,H => fun p => H (p,Fin.elim0)
  | n+1,a,b,H => iteratedLogMarginal n (fun i => a i.succ) (fun i => b i.succ)
      (fun p => -Real.log (∫ s in Icc (a 0) (b 0), Real.exp (-H (p.1,Fin.cons s p.2))))

private lemma iteratedLogMarginal_contDiff (n : ℕ) (a b : Fin n → ℝ) (hab : ∀ i,a i<b i)
    (H : E × (Fin n → ℝ) → ℝ) (hH : ContDiff ℝ 2 H) :
    ContDiff ℝ 2 (iteratedLogMarginal n a b H) := by
  induction n with
  | zero =>
    exact hH.comp (contDiff_id.prodMk contDiff_const)
  | succ n ih =>
    apply ih (fun i => a i.succ) (fun i => b i.succ) (fun i => hab i.succ)
    exact compact_log_marginal_contDiff (H ∘ prependCoordinate n)
      (hH.comp (prependCoordinate (E := E) n).contDiff) (hab 0)

private lemma iteratedLogMarginal_hessian_nonneg (n : ℕ) (a b : Fin n → ℝ)
    (hab : ∀ i,a i<b i) (H : E × (Fin n → ℝ) → ℝ) (hH : ContDiff ℝ 2 H)
    (y : E) {c : ℝ} (hc : 0<c)
    (hfull : ∀ x : Fin n → ℝ,(∀ i,x i∈Icc (a i) (b i)) →
      ∀ v : E × (Fin n → ℝ),0≤fderiv ℝ (fderiv ℝ H) (y,x) v v)
    (hinner : ∀ x : Fin n → ℝ,(∀ i,x i∈Icc (a i) (b i)) →
      ∀ w : Fin n → ℝ,c*(∑ i,(w i)^2)≤fderiv ℝ (fderiv ℝ H) (y,x) (0,w) (0,w))
    (u : E) : 0≤fderiv ℝ (fderiv ℝ (iteratedLogMarginal n a b H)) y u u := by
  induction n with
  | zero =>
    have he : iteratedLogMarginal 0 a b H=fun p => H (inl ℝ E (Fin 0 → ℝ) p) := by
      funext p
      apply congrArg H
      apply Prod.ext
      · rfl
      · exact Subsingleton.elim _ _
    rw [he,hessian_comp_linear_apply H hH]
    exact hfull 0 (fun i => Fin.elim0 i) (u,0)
  | succ n ih =>
    let J := H ∘ prependCoordinate (E := E) n
    have hJ : ContDiff ℝ 2 J := hH.comp (prependCoordinate (E := E) n).contDiff
    let M : E × (Fin n → ℝ) → ℝ :=
      fun p => -Real.log (∫ s in Icc (a 0) (b 0),Real.exp (-J (p,s)))
    have hM : ContDiff ℝ 2 M := compact_log_marginal_contDiff J hJ (hab 0)
    have hmem (x : Fin n → ℝ) (hx : ∀ i,x i∈Icc (a i.succ) (b i.succ))
        (s : ℝ) (hs : s∈Icc (a 0) (b 0)) :
        ∀ i,(Fin.cons s x : Fin (n+1) → ℝ) i∈Icc (a i) (b i) := by
      intro i
      refine Fin.cases hs (fun j => hx j) i
    have hpos (x : Fin n → ℝ) (hx : ∀ i,x i∈Icc (a i.succ) (b i.succ))
        (s : ℝ) (hs : s∈Icc (a 0) (b 0)) :
        0<fderiv ℝ (fderiv ℝ J) ((y,x),s) (0,1) (0,1) := by
      change 0<fderiv ℝ (fderiv ℝ (fun p => H (prependCoordinate n p))) ((y,x),s) (0,1) (0,1)
      rw [hessian_comp_linear_apply H hH]
      have hh := hinner (Fin.cons s x) (hmem x hx s hs) (Fin.cons 1 0)
      simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Pi.zero_apply,
        zero_pow (by decide : 2≠0),Finset.sum_const_zero,one_pow,add_zero,mul_one] at hh
      exact hc.trans_le hh
    change 0≤fderiv ℝ (fderiv ℝ (iteratedLogMarginal n (fun i => a i.succ)
      (fun i => b i.succ) M)) y u u
    apply ih (fun i => a i.succ) (fun i => b i.succ) (fun i => hab i.succ) M hM
    · intro x hx v
      apply compact_log_marginal_hessian_nonneg J hJ (hab 0) (y,x) (hpos x hx)
      intro s hs w
      change 0≤fderiv ℝ (fderiv ℝ (fun p => H (prependCoordinate n p))) ((y,x),s) w w
      rw [hessian_comp_linear_apply H hH]
      exact hfull (Fin.cons s x) (hmem x hx s hs) (prependCoordinate n w)
    · intro x hx w
      apply compact_log_marginal_hessian_ge J hJ (hab 0) (y,x) (0,w) _ (hpos x hx)
      intro s hs z
      change c*(∑ i,(w i)^2)≤fderiv ℝ (fderiv ℝ (fun p => H (prependCoordinate n p)))
        ((y,x),s) ((0,w),z) ((0,w),z)
      rw [hessian_comp_linear_apply H hH]
      have hh := hinner (Fin.cons s x) (hmem x hx s hs) (Fin.cons z w)
      simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ] at hh
      exact (by nlinarith [mul_nonneg hc.le (sq_nonneg z)] :
        c*(∑ i,(w i)^2)≤c*(z^2+∑ i,(w i)^2)).trans hh

lemma box_measure_eq_pi (n : ℕ) (a b : Fin n → ℝ) :
    volume.restrict (Icc a b)=Measure.pi (fun i => volume.restrict (Icc (a i) (b i))) := by
  rw [←pi_univ_Icc]
  exact Measure.restrict_pi_pi (fun _ : Fin n => (volume : Measure ℝ)) _

lemma integral_box_succ (n : ℕ) (a b : Fin (n+1) → ℝ)
    (f : (Fin (n+1) → ℝ) → ℝ) (hf : Continuous f) :
    (∫ x in Icc a b,f x)=∫ x in Icc (fun i : Fin n => a i.succ) (fun i => b i.succ),
      ∫ s in Icc (a 0) (b 0),f (Fin.cons s x) := by
  let μ : Fin (n+1) → Measure ℝ := fun i => volume.restrict (Icc (a i) (b i))
  have he := (measurePreserving_piFinSuccAbove μ 0).symm
  rw [box_measure_eq_pi]
  rw [←he.integral_comp']
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
    Fin.insertNth_zero,Fin.zero_succAbove,Equiv.coe_fn_mk,cast_eq]
  have hcf : Continuous (fun p : ℝ × (Fin n → ℝ) => f (Fin.cons p.1 p.2)) := by
    apply hf.comp
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i <;> fun_prop
  have hi : Integrable (fun p : ℝ × (Fin n → ℝ) => f (Fin.cons p.1 p.2))
      ((μ 0).prod (Measure.pi (fun i : Fin n => μ i.succ))) := by
    have h := hcf.continuousOn.integrableOn_compact (μ := volume)
      ((isCompact_Icc (a := a 0) (b := b 0)).prod (isCompact_Icc (a := fun i : Fin n => a i.succ)
        (b := fun i => b i.succ)))
    rw [←box_measure_eq_pi n]
    dsimp only [μ]
    rw [Measure.prod_restrict]
    exact h
  rw [integral_prod_symm _ hi]
  rw [←box_measure_eq_pi n]

lemma fintype_box_partition_pos {ι : Type*} [Fintype ι] (a b : ι → ℝ) (hab : ∀i,a i<b i)
    (H : (ι → ℝ) → ℝ) (hH : Continuous H) :
    0<∫ x in Icc a b,Real.exp (-H x) := by
  have hm : volume (Icc a b)≠0 := by
    rw [Real.volume_Icc_pi]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hab i))).ne')
  have : NeZero (volume.restrict (Icc a b)) := ⟨fun h => hm (Measure.restrict_eq_zero.mp h)⟩
  exact integral_exp_pos (hH.neg.rexp.continuousOn.integrableOn_compact isCompact_Icc)

lemma box_partition_pos (n : ℕ) (a b : Fin n → ℝ) (hab : ∀ i,a i<b i)
    (H : (Fin n → ℝ) → ℝ) (hH : Continuous H) :
    0<∫ x in Icc a b,Real.exp (-H x) :=
  fintype_box_partition_pos a b hab H hH

private lemma iteratedLogMarginal_eq_neg_log_integral (n : ℕ) (a b : Fin n → ℝ)
    (hab : ∀ i,a i<b i) (H : E × (Fin n → ℝ) → ℝ) (hH : ContDiff ℝ 2 H) (y : E) :
    iteratedLogMarginal n a b H y=-Real.log (∫ x in Icc a b,Real.exp (-H (y,x))) := by
  classical
  induction n with
  | zero =>
    have hx : (Fin.elim0 : Fin 0 → ℝ)∈Icc a b :=
      ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
    rw [Measure.volume_pi_eq_dirac (Fin.elim0 : Fin 0 → ℝ),
      restrict_dirac,ite_eq_left hx,integral_dirac,Real.log_exp,neg_neg]
    rfl
  | succ n ih =>
    let J := H ∘ prependCoordinate (E := E) n
    have hJ : ContDiff ℝ 2 J := hH.comp (prependCoordinate (E := E) n).contDiff
    let M : E × (Fin n → ℝ) → ℝ :=
      fun p => -Real.log (∫ s in Icc (a 0) (b 0),Real.exp (-J (p,s)))
    have hM : ContDiff ℝ 2 M := compact_log_marginal_contDiff J hJ (hab 0)
    change iteratedLogMarginal n (fun i => a i.succ) (fun i => b i.succ) M y=_
    rw [ih (fun i => a i.succ) (fun i => b i.succ) (fun i => hab i.succ) M hM]
    congr 2
    rw [integral_box_succ n a b _ (by fun_prop)]
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    dsimp only [M]
    rw [neg_neg,Real.exp_log (compact_partition_pos J hJ.continuous (hab 0) (y,x))]
    rfl

/-- Pointwise Prékopa on a finite box: joint Hessian positivity at one
parameter slice and strictly positive internal curvature suffice. -/
theorem box_log_marginal_hessian_nonneg (n : ℕ) (a b : Fin n → ℝ)
    (hab : ∀ i,a i<b i) (H : E × (Fin n → ℝ) → ℝ) (hH : ContDiff ℝ 2 H)
    (y : E) {c : ℝ} (hc : 0<c)
    (hfull : ∀ x : Fin n → ℝ,(∀ i,x i∈Icc (a i) (b i)) →
      ∀ v : E × (Fin n → ℝ),0≤fderiv ℝ (fderiv ℝ H) (y,x) v v)
    (hinner : ∀ x : Fin n → ℝ,(∀ i,x i∈Icc (a i) (b i)) →
      ∀ w : Fin n → ℝ,c*(∑ i,(w i)^2)≤fderiv ℝ (fderiv ℝ H) (y,x) (0,w) (0,w))
    (u : E) :
    0≤fderiv ℝ (fderiv ℝ (fun y => -Real.log (∫ x in Icc a b,Real.exp (-H (y,x))))) y u u := by
  have he : (fun y => -Real.log (∫ x in Icc a b,Real.exp (-H (y,x))))=
      iteratedLogMarginal n a b H := by
    funext y
    exact (iteratedLogMarginal_eq_neg_log_integral n a b hab H hH y).symm
  rw [he]
  exact iteratedLogMarginal_hessian_nonneg n a b hab H hH y hc hfull hinner u

/-! ## The auxiliary-potential variance inequality -/

omit [FiniteDimensional ℝ E] in
lemma hasFDerivAt_directional (f : E → ℝ) (hf : ContDiff ℝ 2 f) (x v : E) :
    HasFDerivAt (fun y => fderiv ℝ f y v) ((fderiv ℝ (fderiv ℝ f) x).flip v) x := by
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  convert! ((hd.differentiable (by norm_num) x).hasFDerivAt.clm_apply
    (hasFDerivAt_const v x)) using 1
  simp

omit [FiniteDimensional ℝ E] in
lemma contDiff_directional (f : E → ℝ) (hf : ContDiff ℝ 2 f) (v : E) :
    ContDiff ℝ 1 (fun y => fderiv ℝ f y v) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  fun_prop

omit [FiniteDimensional ℝ E] in
lemma hessian_add (f g : E → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x u v : E) :
    fderiv ℝ (fderiv ℝ (fun y => f y+g y)) x u v=
      fderiv ℝ (fderiv ℝ f) x u v+fderiv ℝ (fderiv ℝ g) x u v := by
  rw [←fderiv_directional _ (hf.add hg)]
  have he : (fun y => fderiv ℝ (fun z => f z+g z) y v)=
      fun y => fderiv ℝ f y v+fderiv ℝ g y v := by
    funext y
    rw [fderiv_fun_add (hf.differentiable (by norm_num) y) (hg.differentiable (by norm_num) y),add_apply]
  rw [he,fderiv_fun_add ((contDiff_directional f hf v).differentiable (by norm_num) x)
    ((contDiff_directional g hg v).differentiable (by norm_num) x),add_apply,
    fderiv_directional f hf,fderiv_directional g hg]

omit [FiniteDimensional ℝ E] in
lemma hessian_mul (f g : E → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x u v : E) :
    fderiv ℝ (fderiv ℝ (fun y => f y*g y)) x u v=
      f x*fderiv ℝ (fderiv ℝ g) x u v+g x*fderiv ℝ (fderiv ℝ f) x u v+
        fderiv ℝ f x u*fderiv ℝ g x v+fderiv ℝ g x u*fderiv ℝ f x v := by
  rw [←fderiv_directional _ (hf.mul hg)]
  have he : (fun y => fderiv ℝ (fun z => f z*g z) y v)=
      fun y => f y*fderiv ℝ g y v+g y*fderiv ℝ f y v := by
    funext y
    have h := congrArg (fun L : E →L[ℝ] ℝ => L v)
      (((hf.differentiable (by norm_num) y).hasFDerivAt.mul
        (hg.differentiable (by norm_num) y).hasFDerivAt).fderiv)
    exact h
  rw [he]
  have h := congrArg (fun L : E →L[ℝ] ℝ => L u)
    ((((hf.differentiable (by norm_num) x).hasFDerivAt.mul (hasFDerivAt_directional g hg x v)).add
      ((hg.differentiable (by norm_num) x).hasFDerivAt.mul (hasFDerivAt_directional f hf x v))).fderiv)
  change (fderiv ℝ (fun y => f y*fderiv ℝ g y v+g y*fderiv ℝ f y v) x) u=_ at h
  rw [h]
  simp only [add_apply,smul_apply,ContinuousLinearMap.flip_apply,smul_eq_mul]
  ring

omit [FiniteDimensional ℝ E] in
lemma hessian_linear (A : E →L[ℝ] ℝ) (x u v : E) :
    fderiv ℝ (fderiv ℝ A) x u v=0 := by
  have he : fderiv ℝ A=fun _ => A := funext (fun y => A.fderiv)
  rw [he]
  simp

omit [FiniteDimensional ℝ E] in
lemma fderiv_mul_apply (f g : E → ℝ) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (x u : E) :
    fderiv ℝ (fun y => f y*g y) x u=f x*fderiv ℝ g x u+g x*fderiv ℝ f x u :=
  congrArg (fun L : E →L[ℝ] ℝ => L u)
    (((hf.differentiable (by norm_num) x).hasFDerivAt.mul
      (hg.differentiable (by norm_num) x).hasFDerivAt).fderiv)

private def auxiliaryPotential (H F G : E → ℝ) (c : ℝ) (p : ℝ × E) : ℝ :=
  H p.2+((-1)*p.1)*F p.2+((1/(2*c))*p.1*p.1)*G p.2

omit [FiniteDimensional ℝ E] in
private lemma auxiliaryPotential_contDiff (H F G : E → ℝ) (hH : ContDiff ℝ 2 H)
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) (c : ℝ) :
    ContDiff ℝ 2 (auxiliaryPotential H F G c) := by
  unfold auxiliaryPotential
  fun_prop

omit [FiniteDimensional ℝ E] in
private lemma auxiliaryPotential_hessian (H F G : E → ℝ) (hH : ContDiff ℝ 2 H)
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) {c : ℝ} (hc : c≠0)
    (x w : E) (t : ℝ) :
    fderiv ℝ (fderiv ℝ (auxiliaryPotential H F G c)) (0,x) (t,w) (t,w)=
      fderiv ℝ (fderiv ℝ H) x w w-2*t*fderiv ℝ F x w+t^2*G x/c := by
  change fderiv ℝ (fderiv ℝ (fun p : ℝ × E =>
    H ((snd ℝ ℝ E) p)+((-1)*((fst ℝ ℝ E) p))*F ((snd ℝ ℝ E) p)+
      ((1/(2*c))*((fst ℝ ℝ E) p)*((fst ℝ ℝ E) p))*G ((snd ℝ ℝ E) p)))
    (0,x) (t,w) (t,w)=_
  simp (disch := fun_prop) only [hessian_add,hessian_mul,
    hessian_linear,fderiv_mul_apply,fderiv_fun_const,ContinuousLinearMap.fderiv,
    Pi.zero_apply,zero_apply,fderiv_zero,zero_mul,mul_zero,zero_add,add_zero,
    hessian_comp_linear_apply H hH,fderiv_comp_linear_apply F (hF.of_le (by norm_num)),
    ]
  simp only [coe_fst',coe_snd',zero_mul,mul_zero,zero_add,add_zero]
  field_simp [hc]
  ring

lemma derivative_eq_sum_coordinates {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : (ι → ℝ) →L[ℝ] ℝ) (w : ι → ℝ) : L w=∑ i,w i*L (Pi.single i 1) := by
  have he : w=∑ i,w i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply,Pi.smul_apply]
  conv_lhs => rw [he,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul,smul_eq_mul]

lemma derivative_sq_le_gradient_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : (ι → ℝ) →L[ℝ] ℝ) (w : ι → ℝ) :
    (L w)^2≤(∑ i,(L (Pi.single i 1))^2)*(∑ i,(w i)^2) := by
  rw [derivative_eq_sum_coordinates]
  simpa only [mul_comm] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w (fun i => L (Pi.single i 1))

private lemma scalar_block_nonneg {a b d c t : ℝ} (ha : 0≤a) (hb : 0≤b)
    (hc : 0<c) (hd : d^2≤a*b) : 0≤c*a-2*t*d+t^2*b/c := by
  suffices hh : 0≤c^2*a-2*c*t*d+t^2*b by
    have he : (c*a-2*t*d+t^2*b/c)*c=c^2*a-2*c*t*d+t^2*b := by
      field_simp
    exact nonneg_of_mul_nonneg_left (he.symm ▸ hh) hc
  rcases eq_or_lt_of_le ha with h | h
  · have hzero : a=0 := h.symm
    have hd0 : d=0 := by rw [hzero,zero_mul] at hd; nlinarith [sq_nonneg d]
    simp only [hzero,hd0,mul_zero,sub_self,zero_add]
    positivity
  · have hsq := sq_nonneg (c*a-t*d)
    have hprod := mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hd)
    have hp : 0≤a*(c^2*a-2*c*t*d+t^2*b) := by nlinarith
    exact nonneg_of_mul_nonneg_right hp h

omit [FiniteDimensional ℝ E] in
lemma fderiv_add_apply (f g : E → ℝ) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (x u : E) :
    fderiv ℝ (fun y => f y+g y) x u=fderiv ℝ f x u+fderiv ℝ g x u := by
  rw [fderiv_fun_add (hf.differentiable (by norm_num) x) (hg.differentiable (by norm_num) x),add_apply]

omit [FiniteDimensional ℝ E] in
private lemma auxiliaryPotential_fderiv (H F G : E → ℝ) (hH : ContDiff ℝ 2 H)
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) (c : ℝ) (x : E) :
    fderiv ℝ (auxiliaryPotential H F G c) (0,x) (1,0) = -F x := by
  have hH1 : ContDiff ℝ 1 H := hH.of_le (by norm_num)
  have hF1 : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  have hG1 : ContDiff ℝ 1 G := hG.of_le (by norm_num)
  change fderiv ℝ (fun p : ℝ × E =>
    H ((snd ℝ ℝ E) p)+((-1)*((fst ℝ ℝ E) p))*F ((snd ℝ ℝ E) p)+
      ((1/(2*c))*((fst ℝ ℝ E) p)*((fst ℝ ℝ E) p))*G ((snd ℝ ℝ E) p))
    (0,x) (1,0)=_
  simp (disch := fun_prop) only [fderiv_add_apply,fderiv_mul_apply,fderiv_fun_const,
    ContinuousLinearMap.fderiv,Pi.zero_apply,zero_apply,mul_zero,add_zero,
    fderiv_comp_linear_apply H (hH.of_le (by norm_num))]
  simp only [coe_fst',coe_snd',zero_mul,mul_zero,zero_add,add_zero,map_zero,mul_one,mul_neg_one]

private lemma auxiliaryPotential_hessian_nonneg {n : ℕ} (H F G : (Fin n → ℝ) → ℝ)
    (hH : ContDiff ℝ 2 H) (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    {c : ℝ} (hc : 0<c) (x : Fin n → ℝ)
    (hcurv : ∀ w,c*(∑ i,(w i)^2)≤fderiv ℝ (fderiv ℝ H) x w w)
    (hgrad : (∑ i,(fderiv ℝ F x (Pi.single i 1))^2)≤G x)
    (v : ℝ × (Fin n → ℝ)) :
    0≤fderiv ℝ (fderiv ℝ (auxiliaryPotential H F G c)) (0,x) v v := by
  rw [show v=(v.1,v.2) from rfl,auxiliaryPotential_hessian H F G hH hF hG hc.ne']
  have hw : 0≤∑ i,(v.2 i)^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hG0 : 0≤G x := (Finset.sum_nonneg (fun i _ => sq_nonneg _)).trans hgrad
  have hd : (fderiv ℝ F x v.2)^2≤(∑ i,(v.2 i)^2)*G x := by
    have h := derivative_sq_le_gradient_sum (fderiv ℝ F x) v.2
    exact h.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hgrad hw)
  have hs := scalar_block_nonneg hw hG0 hc hd (t := v.1)
  linarith [hcurv v.2]

/-- Weighted-integral form of the variance inequality on a finite box. -/
lemma box_variance_integrals_le (n : ℕ) (a b : Fin n → ℝ) (hab : ∀ i,a i<b i)
    (H F G : (Fin n → ℝ) → ℝ)
    (hH : ContDiff ℝ 2 H) (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    {c : ℝ} (hc : 0<c)
    (hcurv : ∀ x∈Icc a b,∀ w,c*(∑ i,(w i)^2)≤fderiv ℝ (fderiv ℝ H) x w w)
    (hgrad : ∀ x∈Icc a b,(∑ i,(fderiv ℝ F x (Pi.single i 1))^2)≤G x) :
    (∫ x in Icc a b,(F x)^2*Real.exp (-H x))/(∫ x in Icc a b,Real.exp (-H x))-
      ((∫ x in Icc a b,F x*Real.exp (-H x))/(∫ x in Icc a b,Real.exp (-H x)))^2 ≤
    (∫ x in Icc a b,G x*Real.exp (-H x))/(c*(∫ x in Icc a b,Real.exp (-H x))) := by
  let W := auxiliaryPotential H F G c
  have hW : ContDiff ℝ 2 W := auxiliaryPotential_contDiff H F G hH hF hG c
  have hmem (x : Fin n → ℝ) (hx : ∀ i,x i∈Icc (a i) (b i)) : x∈Icc a b :=
    ⟨fun i => (hx i).1,fun i => (hx i).2⟩
  have hfull : ∀ x,(∀ i,x i∈Icc (a i) (b i))→∀v,0≤fderiv ℝ (fderiv ℝ W) (0,x) v v := by
    intro x hx v
    exact auxiliaryPotential_hessian_nonneg H F G hH hF hG hc x
      (hcurv x (hmem x hx)) (hgrad x (hmem x hx)) v
  have hinner : ∀ x,(∀ i,x i∈Icc (a i) (b i))→∀w,c*(∑i,(w i)^2)≤
      fderiv ℝ (fderiv ℝ W) (0,x) (0,w) (0,w) := by
    intro x hx w
    rw [auxiliaryPotential_hessian H F G hH hF hG hc.ne']
    simpa using hcurv x (hmem x hx) w
  have hp := box_log_marginal_hessian_nonneg n a b hab W hW (0:ℝ) hc hfull hinner 1
  rw [hessian_log_integral_compact W hW isCompact_Icc
    (fun y => box_partition_pos n a b hab (fun x => W (y,x)) (by fun_prop))] at hp
  change 0≤_ at hp
  dsimp only [W] at hp
  simp_rw [auxiliaryPotential_fderiv H F G hH hF hG c,
    auxiliaryPotential_hessian H F G hH hF hG hc.ne'] at hp
  simp only [map_zero,mul_zero,sub_zero,one_pow,one_mul,zero_add] at hp
  simp only [auxiliaryPotential,mul_zero,zero_mul,add_zero] at hp
  have he : (∫ x in Icc a b,(-F x*-F x-G x/c)*Real.exp (-H x))=
      (∫ x in Icc a b,(F x)^2*Real.exp (-H x))-
      (∫ x in Icc a b,G x*Real.exp (-H x))/c := by
    have h1 : IntegrableOn (fun x => (F x)^2*Real.exp (-H x)) (Icc a b) :=
      ((hF.continuous.pow 2).mul hH.continuous.neg.rexp).continuousOn.integrableOn_compact isCompact_Icc
    have h2 : IntegrableOn (fun x => (G x*Real.exp (-H x))/c) (Icc a b) :=
      ((hG.continuous.mul hH.continuous.neg.rexp).div_const c).continuousOn.integrableOn_compact isCompact_Icc
    calc
      _=∫ x in Icc a b,(F x)^2*Real.exp (-H x)-(G x*Real.exp (-H x))/c := by
        apply integral_congr_ae
        exact ae_of_all _ (fun x => by ring)
      _=_ := by rw [integral_sub h1 h2,integral_div]
  rw [he] at hp
  simp_rw [neg_mul,integral_neg] at hp
  have hZ := (box_partition_pos n a b hab H hH.continuous).ne'
  have heq :
      (-(∫ x in Icc a b,F x*Real.exp (-H x)))*
          (-(∫ x in Icc a b,F x*Real.exp (-H x)))/(∫ x in Icc a b,Real.exp (-H x))^2-
          ((∫ x in Icc a b,(F x)^2*Real.exp (-H x))-
            (∫ x in Icc a b,G x*Real.exp (-H x))/c)/(∫ x in Icc a b,Real.exp (-H x)) =
      (∫ x in Icc a b,G x*Real.exp (-H x))/(c*(∫ x in Icc a b,Real.exp (-H x)))-
        ((∫ x in Icc a b,(F x)^2*Real.exp (-H x))/(∫ x in Icc a b,Real.exp (-H x))-
          ((∫ x in Icc a b,F x*Real.exp (-H x))/(∫ x in Icc a b,Real.exp (-H x)))^2) := by
    field_simp
    ring
  rw [heq] at hp
  exact sub_nonneg.mp hp

lemma integral_tilted_neg {T : Type*} [MeasurableSpace T] (μ : Measure T) (H F : T → ℝ) :
    (∫ x,F x ∂(μ.tilted (fun x => -H x)))=
      (∫ x,F x*Real.exp (-H x) ∂μ)/(∫ x,Real.exp (-H x) ∂μ) := by
  rw [integral_tilted,←integral_div]
  apply integral_congr_ae
  exact ae_of_all _ (fun x => by simp only [smul_eq_mul];ring)

lemma variance_tilted_compact {T : Type*} [TopologicalSpace T] [T2Space T] [MeasurableSpace T]
    [BorelSpace T] (μ : Measure T) [IsLocallyFiniteMeasure μ]
    (H F : T → ℝ) (hH : Continuous H) (hF : Continuous F)
    {s : Set T} (hs : IsCompact s) (hZ : (∫ x in s,Real.exp (-H x) ∂μ)≠0) :
    _root_.ProbabilityTheory.variance F ((μ.restrict s).tilted (fun x => -H x))=
      (∫ x in s,(F x)^2*Real.exp (-H x) ∂μ)/(∫ x in s,Real.exp (-H x) ∂μ)-
      ((∫ x in s,F x*Real.exp (-H x) ∂μ)/(∫ x in s,Real.exp (-H x) ∂μ))^2 := by
  rw [_root_.ProbabilityTheory.variance_eq_integral hF.measurable.aemeasurable,
    integral_tilted_neg,integral_tilted_neg,
    integral_centered_square_compact μ F (fun x => Real.exp (-H x)) hF hH.neg.rexp hs hZ]
  field_simp

/-- A dimension-independent variance bound with a smooth gradient majorant. -/
theorem box_variance_le (n : ℕ) (a b : Fin n → ℝ) (hab : ∀ i,a i<b i)
    (H F G : (Fin n → ℝ) → ℝ)
    (hH : ContDiff ℝ 2 H) (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    {c : ℝ} (hc : 0<c)
    (hcurv : ∀ x∈Icc a b,∀ w,c*(∑ i,(w i)^2)≤fderiv ℝ (fderiv ℝ H) x w w)
    (hgrad : ∀ x∈Icc a b,(∑ i,(fderiv ℝ F x (Pi.single i 1))^2)≤G x) :
    _root_.ProbabilityTheory.variance F ((volume.restrict (Icc a b)).tilted (fun x => -H x))≤
      (∫ x,G x ∂((volume.restrict (Icc a b)).tilted (fun x => -H x)))/c := by
  rw [variance_tilted_compact volume H F hH.continuous hF.continuous isCompact_Icc
    (box_partition_pos n a b hab H hH.continuous).ne',integral_tilted_neg]
  convert box_variance_integrals_le n a b hab H F G hH hF hG hc hcurv hgrad using 1
  ring

/-! ## Convex penalties and product-ball domains -/

section DomainRestriction

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
lemma piCongrLeft_apply (e : κ ≃ ι) (x : κ → ℝ) (i : ι) :
    ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : ι => ℝ) e x i=x (e.symm i) := by
  change Equiv.piCongrLeft (fun _ : ι => ℝ) e x i=_
  simp [Equiv.piCongrLeft_apply]

omit [DecidableEq ι] [DecidableEq κ] in
lemma integral_box_reindex (e : κ ≃ ι) (a b : ι → ℝ) (f : (ι → ℝ) → ℝ) :
    (∫ x in Icc (fun j => a (e j)) (fun j => b (e j)),
      f (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : ι => ℝ) e x))=
    ∫ x in Icc a b,f x := by
  have he := volume_measurePreserving_piCongrLeft (fun _ : ι => ℝ) e
  have hs : (MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e) ⁻¹' Icc a b=
      Icc (fun j => a (e j)) (fun j => b (e j)) := by
    ext x
    simp only [mem_preimage,mem_Icc,Pi.le_def,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply,eq_rec_constant]
    change (∀i,a i≤x (e.symm i)) ∧ (∀i,x (e.symm i)≤b i) ↔ _
    constructor
    · intro h
      exact ⟨fun j => by simpa using h.1 (e j),fun j => by simpa using h.2 (e j)⟩
    · intro h
      exact ⟨fun i => by simpa using h.1 (e.symm i),fun i => by simpa using h.2 (e.symm i)⟩
  have hh := he.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _) f (Icc a b)
  rw [hs] at hh
  exact hh

omit [Fintype ι] [Fintype κ] in
lemma piCongrLeft_single (e : κ ≃ ι) (j : κ) :
    ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : ι => ℝ) e (Pi.single j 1)=Pi.single (e j) 1 := by
  ext i
  simp only [piCongrLeft_apply,Pi.single_apply]
  congr 1
  exact propext e.symm_apply_eq

omit [DecidableEq ι] in
/-- Pointwise marginal convexity is independent of the enumeration of the
integrated coordinates. -/
lemma fintype_box_log_marginal_hessian_nonneg (a b : ι → ℝ)
    (hab : ∀i,a i<b i) (H : E × (ι → ℝ) → ℝ) (hH : ContDiff ℝ 2 H)
    (y : E) {c : ℝ} (hc : 0<c)
    (hfull : ∀x∈Icc a b,∀v,0≤fderiv ℝ (fderiv ℝ H) (y,x) v v)
    (hinner : ∀x∈Icc a b,∀w,
      c*(∑i,(w i)^2)≤fderiv ℝ (fderiv ℝ H) (y,x) (0,w) (0,w)) (u : E) :
    0≤fderiv ℝ (fderiv ℝ (fun z => -Real.log (∫x in Icc a b,Real.exp (-H (z,x))))) y u u := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let A := ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : ι => ℝ) e
  let P : E × (Fin (Fintype.card ι) → ℝ) →L[ℝ] E × (ι → ℝ) :=
    (fst ℝ E _).prod (A.toContinuousLinearMap.comp (snd ℝ E _))
  have hmem (x : Fin (Fintype.card ι) → ℝ)
      (hx : ∀i,x i∈Icc (a (e i)) (b (e i))) : A x∈Icc a b :=
    ⟨fun i => by simpa [A,piCongrLeft_apply] using (hx (e.symm i)).1,
      fun i => by simpa [A,piCongrLeft_apply] using (hx (e.symm i)).2⟩
  have hh := box_log_marginal_hessian_nonneg (Fintype.card ι)
    (fun i => a (e i)) (fun i => b (e i)) (fun i => hab (e i))
    (fun p => H (P p)) (hH.comp P.contDiff) y hc
    (by
      intro x hx v
      rw [hessian_comp_linear_apply H hH P]
      exact hfull (A x) (hmem x hx) (P v))
    (by
      intro x hx w
      rw [hessian_comp_linear_apply H hH P]
      have hsum : (∑i,(A w i)^2)=∑j,(w j)^2 := by
        simpa only [A,piCongrLeft_apply] using e.symm.sum_comp (fun j => (w j)^2)
      change c*(∑i,(w i)^2)≤fderiv ℝ (fderiv ℝ H) (y,A x) (0,A w) (0,A w)
      simpa only [hsum] using hinner (A x) (hmem x hx) (A w)) u
  have he : (fun z => -Real.log (∫x in Icc (fun i => a (e i)) (fun i => b (e i)),
      Real.exp (-H (P (z,x)))))=
      fun z => -Real.log (∫x in Icc a b,Real.exp (-H (z,x))) := by
    funext z
    congr 2
    exact integral_box_reindex e a b (fun x => Real.exp (-H (z,x)))
  rwa [he] at hh

lemma fintype_box_variance_integrals_le (a b : ι → ℝ) (hab : ∀ i,a i<b i)
    (H F G : (ι → ℝ) → ℝ)
    (hH : ContDiff ℝ 2 H) (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    {c : ℝ} (hc : 0<c)
    (hcurv : ∀ x∈Icc a b,∀ w,c*(∑ i,(w i)^2)≤fderiv ℝ (fderiv ℝ H) x w w)
    (hgrad : ∀ x∈Icc a b,(∑ i,(fderiv ℝ F x (Pi.single i 1))^2)≤G x) :
    (∫ x in Icc a b,(F x)^2*Real.exp (-H x))/(∫ x in Icc a b,Real.exp (-H x))-
      ((∫ x in Icc a b,F x*Real.exp (-H x))/(∫ x in Icc a b,Real.exp (-H x)))^2 ≤
    (∫ x in Icc a b,G x*Real.exp (-H x))/(c*(∫ x in Icc a b,Real.exp (-H x))) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let A := ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : ι => ℝ) e
  have hmem (x : Fin (Fintype.card ι) → ℝ)
      (hx : x∈Icc (fun j => a (e j)) (fun j => b (e j))) : A x∈Icc a b :=
    ⟨fun i => by simpa [A,piCongrLeft_apply] using hx.1 (e.symm i),
      fun i => by simpa [A,piCongrLeft_apply] using hx.2 (e.symm i)⟩
  have hh := box_variance_integrals_le (Fintype.card ι) (fun j => a (e j)) (fun j => b (e j))
    (fun j => hab (e j)) (fun x => H (A x)) (fun x => F (A x)) (fun x => G (A x))
    (hH.comp A.contDiff) (hF.comp A.contDiff) (hG.comp A.contDiff) hc
    (by
      intro x hx w
      change c*(∑i,(w i)^2)≤fderiv ℝ (fderiv ℝ (fun z => H (A.toContinuousLinearMap z))) x w w
      rw [hessian_comp_linear_apply H hH A.toContinuousLinearMap]
      simp only [ContinuousLinearEquiv.coe_coe]
      have hsum : (∑i,(A w i)^2)=∑j,(w j)^2 := by
        simpa only [A,piCongrLeft_apply] using e.symm.sum_comp (fun j => (w j)^2)
      simpa only [hsum] using hcurv (A x) (hmem x hx) (A w))
    (by
      intro x hx
      change (∑ j,(fderiv ℝ (fun z => F (A.toContinuousLinearMap z)) x (Pi.single j 1))^2)≤G (A x)
      simp_rw [fderiv_comp_linear_apply F (hF.of_le (by norm_num)) A.toContinuousLinearMap]
      simp only [ContinuousLinearEquiv.coe_coe]
      have hsum : (∑j,(fderiv ℝ F (A x) (A (Pi.single j 1)))^2)=
          ∑i,(fderiv ℝ F (A x) (Pi.single i 1))^2 := by
        simp only [A,piCongrLeft_single]
        exact e.sum_comp (fun i => (fderiv ℝ F (A x) (Pi.single i 1))^2)
      rw [hsum]
      exact hgrad (A x) (hmem x hx))
  have hint (f : (ι → ℝ) → ℝ) :
      (∫x in Icc (fun j => a (e j)) (fun j => b (e j)),f (A x))=∫x in Icc a b,f x :=
    integral_box_reindex e a b f
  rw [hint (fun x => (F x)^2*Real.exp (-H x)),hint (fun x => Real.exp (-H x)),
    hint (fun x => F x*Real.exp (-H x)),hint (fun x => G x*Real.exp (-H x))] at hh
  exact hh

lemma hasDerivAt_positivePart_pow (n : ℕ) (hn : 2≤n) (x : ℝ) :
    HasDerivAt (fun x : ℝ => (max x 0)^n) ((n:ℝ)*(max x 0)^(n-1)) x := by
  have hh (y : ℝ) (hy : y≠0) :
      HasDerivAt (fun x : ℝ => (max x 0)^n) ((n:ℝ)*(max y 0)^(n-1)) y := by
    rcases lt_or_gt_of_ne hy with hneg | hpos
    · have he : (fun x : ℝ => (max x 0)^n)=ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [eventually_lt_nhds hneg] with x hx
        simp [max_eq_right hx.le,show n≠0 by omega]
      rw [he.hasDerivAt_iff]
      simpa [max_eq_right hneg.le,show n-1≠0 by omega] using hasDerivAt_const y (0:ℝ)
    · have he : (fun x : ℝ => (max x 0)^n)=ᶠ[𝓝 y] fun x => x^n := by
        filter_upwards [eventually_gt_nhds hpos] with x hx
        rw [max_eq_left hx.le]
      rw [he.hasDerivAt_iff]
      simpa only [max_eq_left hpos.le] using hasDerivAt_pow n y
  by_cases hx : x=0
  · subst x
    exact hasDerivAt_of_hasDerivAt_of_ne hh (by fun_prop) (by fun_prop)
  · exact hh x hx

def positiveBarrier (x : ℝ) : ℝ := (max x 0)^4

lemma positiveBarrier_contDiff : ContDiff ℝ 2 positiveBarrier := by
  have hd : deriv positiveBarrier=fun x : ℝ => 4*(max x 0)^3 := by
    funext x
    exact (hasDerivAt_positivePart_pow 4 (by omega) x).deriv
  have hd' (x : ℝ) : HasDerivAt (fun x : ℝ => 4*(max x 0)^3) (12*(max x 0)^2) x := by
    have h := (hasDerivAt_positivePart_pow 3 (by omega) x).const_mul 4
    change HasDerivAt (fun x : ℝ => 4*(max x 0)^3) (4*(3*(max x 0)^2)) x at h
    convert! h using 1
    ring
  rw [show (2:ℕ∞ω)=1+1 by rfl,contDiff_succ_iff_deriv]
  refine ⟨fun x => (hasDerivAt_positivePart_pow 4 (by omega) x).differentiableAt,?_,?_⟩
  · norm_num
  · rw [hd,contDiff_one_iff_deriv]
    refine ⟨fun x => (hd' x).differentiableAt,?_⟩
    have he : deriv (fun x : ℝ => 4*(max x 0)^3)=fun x => 12*(max x 0)^2 :=
      funext (fun x => (hd' x).deriv)
    rw [he]
    fun_prop

lemma positiveBarrier_deriv (x : ℝ) : deriv positiveBarrier x=4*(max x 0)^3 :=
  (hasDerivAt_positivePart_pow 4 (by omega) x).deriv

lemma positiveBarrier_deriv2 (x : ℝ) : deriv (deriv positiveBarrier) x=12*(max x 0)^2 := by
  have he : deriv positiveBarrier=fun x : ℝ => 4*(max x 0)^3 := funext positiveBarrier_deriv
  rw [he]
  have h := ((hasDerivAt_positivePart_pow 3 (by omega) x).const_mul 4).deriv
  change deriv (fun y : ℝ => 4*(max y 0)^3) x=4*(3*(max x 0)^2) at h
  rw [h]
  ring

lemma positiveBarrier_nonneg (x : ℝ) : 0≤positiveBarrier x := by unfold positiveBarrier;positivity
lemma positiveBarrier_eq_zero {x : ℝ} : positiveBarrier x=0 ↔ x≤0 := by
  simp [positiveBarrier]
lemma positiveBarrier_pos {x : ℝ} : 0<positiveBarrier x ↔ 0<x := by
  constructor
  · intro h
    by_contra hn
    have hz := positiveBarrier_eq_zero.mpr (le_of_not_gt hn)
    linarith
  · intro h
    exact pow_pos (h.trans_le (le_max_left x 0)) 4


omit [FiniteDimensional ℝ E] in
lemma fderiv_scalar_comp_apply (g : ℝ → ℝ) (f : E → ℝ)
    (hg : ContDiff ℝ 1 g) (hf : ContDiff ℝ 1 f) (x u : E) :
    fderiv ℝ (fun y => g (f y)) x u=deriv g (f x)*fderiv ℝ f x u := by
  have h := ((hg.differentiable (by norm_num) (f x)).hasDerivAt.comp_hasFDerivAt x
    (hf.differentiable (by norm_num) x).hasFDerivAt).fderiv
  have h' := congrArg (fun L : E →L[ℝ] ℝ => L u) h
  simpa only [Function.comp_def,smul_apply,smul_eq_mul] using h'

omit [FiniteDimensional ℝ E] in
lemma hessian_scalar_comp_apply (g : ℝ → ℝ) (f : E → ℝ)
    (hg : ContDiff ℝ 2 g) (hf : ContDiff ℝ 2 f) (x u v : E) :
    fderiv ℝ (fderiv ℝ (fun y => g (f y))) x u v=
      deriv (deriv g) (f x)*fderiv ℝ f x u*fderiv ℝ f x v+
        deriv g (f x)*fderiv ℝ (fderiv ℝ f) x u v := by
  have hgf : ContDiff ℝ 2 (fun y => g (f y)) := hg.comp hf
  rw [←fderiv_directional _ hgf]
  have hdg : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv.mp hg).2.2
  have he : (fun y => fderiv ℝ (fun z => g (f z)) y v)=fun y => deriv g (f y)*fderiv ℝ f y v :=
    funext (fun y => fderiv_scalar_comp_apply g f (hg.of_le (by norm_num)) (hf.of_le (by norm_num)) y v)
  have hdf : ContDiff ℝ 1 (fun y => deriv g (f y)) := hdg.comp (hf.of_le (by norm_num))
  rw [he,fderiv_mul_apply _ _ hdf (contDiff_directional f hf v),
    fderiv_scalar_comp_apply _ f hdg (hf.of_le (by norm_num)),fderiv_directional f hf]
  ring

omit [FiniteDimensional ℝ E] in
lemma positiveBarrier_comp_hessian_nonneg (f : E → ℝ) (hf : ContDiff ℝ 2 f)
    (x u : E) (hcurv : 0≤fderiv ℝ (fderiv ℝ f) x u u) :
    0≤fderiv ℝ (fderiv ℝ (fun y => positiveBarrier (f y))) x u u := by
  rw [hessian_scalar_comp_apply positiveBarrier f positiveBarrier_contDiff hf,
    positiveBarrier_deriv,positiveBarrier_deriv2]
  have h1 : 0≤12*(max (f x) 0)^2*(fderiv ℝ f x u)^2 := by positivity
  have h2 : 0≤4*(max (f x) 0)^3*fderiv ℝ (fderiv ℝ f) x u u := by positivity
  nlinarith

lemma tendsto_integral_mul_exp_barrier {T : Type*} [MeasurableSpace T]
    (μ : Measure T) (f B : T → ℝ) (hf : Integrable f μ) (hB : Measurable B)
    (hB0 : ∀ x,0≤B x) :
    Tendsto (fun n : ℕ => ∫ x,f x*Real.exp (-((n:ℝ)*B x)) ∂μ) atTop
      (𝓝 (∫ x in {x | B x=0},f x ∂μ)) := by
  rw [←integral_indicator (measurableSet_eq_fun hB measurable_const)]
  apply tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
  · intro n
    exact hf.aestronglyMeasurable.mul
      ((hB.const_mul (n:ℝ)).neg.exp.aestronglyMeasurable)
  · exact hf.norm
  · intro n
    apply ae_of_all
    intro x
    rw [norm_mul]
    simp only [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    have he : Real.exp (-((n:ℝ)*B x))≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg n) (hB0 x)))
    simpa using mul_le_mul_of_nonneg_left he (norm_nonneg (f x))
  · apply ae_of_all
    intro x
    by_cases hx : B x=0
    · simp [hx]
    · have hpos : 0<B x := lt_of_le_of_ne (hB0 x) (Ne.symm hx)
      have hlim := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const hpos)
      simpa [hx] using (tendsto_const_nhds (x := f x)).mul hlim

omit [DecidableEq ι] [DecidableEq κ] in
lemma tendsto_compact_barrier_integral (H F B : (ι → ℝ) → ℝ)
    (hH : Continuous H) (hF : Continuous F) (hB : Continuous B) (hB0 : ∀ x,0≤B x)
    {s : Set (ι → ℝ)} (hs : IsCompact s) :
    Tendsto (fun k : ℕ => ∫ x in s,F x*Real.exp (-(H x+(k:ℝ)*B x))) atTop
      (𝓝 (∫ x in s∩{x | B x=0},F x*Real.exp (-H x))) := by
  have h := tendsto_integral_mul_exp_barrier (volume.restrict s)
    (fun x => F x*Real.exp (-H x)) B
    ((hF.mul hH.neg.rexp).continuousOn.integrableOn_compact hs) hB.measurable hB0
  rw [Measure.restrict_restrict (measurableSet_eq_fun hB.measurable measurable_const),inter_comm] at h
  convert h using 1
  funext k
  apply integral_congr_ae
  exact ae_of_all _ (fun x => by dsimp only;rw [neg_add,Real.exp_add];ring)

omit [FiniteDimensional ℝ E] in
lemma hessian_const_mul (r : ℝ) (f : E → ℝ) (hf : ContDiff ℝ 2 f) (x u v : E) :
    fderiv ℝ (fderiv ℝ (fun y => r*f y)) x u v=r*fderiv ℝ (fderiv ℝ f) x u v := by
  rw [hessian_mul (fun _ => r) f contDiff_const hf]
  simp only [fderiv_fun_const,Pi.zero_apply,fderiv_zero,zero_apply,mul_zero,add_zero,zero_mul]

/-- Convex penalization preserves the variance bound while restricting the domain. -/
theorem barrier_variance_le (a b : ι → ℝ) (hab : ∀ i,a i<b i)
    (H F G B : (ι → ℝ) → ℝ)
    (hH : ContDiff ℝ 2 H) (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) (hB : ContDiff ℝ 2 B)
    (hB0 : ∀ x,0≤B x) (hBc : ∀ x∈Icc a b,∀w,0≤fderiv ℝ (fderiv ℝ B) x w w)
    {c : ℝ} (hc : 0<c)
    (hcurv : ∀ x∈Icc a b,∀ w,c*(∑ i,(w i)^2)≤fderiv ℝ (fderiv ℝ H) x w w)
    (hgrad : ∀ x∈Icc a b,(∑ i,(fderiv ℝ F x (Pi.single i 1))^2)≤G x)
    (hZ : 0<∫ x in Icc a b∩{x | B x=0},Real.exp (-H x)) :
    _root_.ProbabilityTheory.variance F
        ((volume.restrict (Icc a b∩{x | B x=0})).tilted (fun x => -H x))≤
      (∫ x,G x ∂((volume.restrict (Icc a b∩{x | B x=0})).tilted (fun x => -H x)))/c := by
  have hs : IsCompact (Icc a b∩{x | B x=0}) :=
    isCompact_Icc.inter_right (isClosed_eq hB.continuous continuous_const)
  rw [variance_tilted_compact volume H F hH.continuous hF.continuous hs hZ.ne',integral_tilted_neg]
  have hbound (k : ℕ) := fintype_box_variance_integrals_le a b hab
    (fun x => H x+(k:ℝ)*B x) F G (hH.add (contDiff_const.mul hB)) hF hG hc
    (by
      intro x hx w
      rw [hessian_add H _ hH (contDiff_const.mul hB),hessian_const_mul _ B hB]
      exact (hcurv x hx w).trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) (hBc x hx w)))) hgrad
  have hI (f : (ι → ℝ) → ℝ) (hf : Continuous f) :=
    tendsto_compact_barrier_integral H f B hH.continuous hf hB.continuous hB0
      (isCompact_Icc (a := a) (b := b))
  have hzlim := hI (fun _ => 1) continuous_const
  simp only [one_mul] at hzlim
  have hvar := ((hI (fun x => (F x)^2) (hF.continuous.pow 2)).div hzlim hZ.ne').sub
    (((hI F hF.continuous).div hzlim hZ.ne').pow 2)
  have hrhs := ((hI G hG.continuous).div hzlim hZ.ne').div_const c
  apply le_of_tendsto_of_tendsto' hvar hrhs
  intro k
  simpa only [Pi.div_apply,div_div,mul_comm] using hbound k


omit [FiniteDimensional ℝ E] in
lemma hessian_finset_sum {J : Type*} (s : Finset J) (f : J → E → ℝ)
    (hf : ∀i,ContDiff ℝ 2 (f i)) (x u v : E) :
    fderiv ℝ (fderiv ℝ (fun y => ∑i∈s,f i y)) x u v=
      ∑i∈s,fderiv ℝ (fderiv ℝ (f i)) x u v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have hs : ContDiff ℝ 2 (fun y => ∑j∈s,f j y) := by fun_prop
    rw [hessian_add _ _ (hf i) hs,ih]

omit [FiniteDimensional ℝ E] in
lemma hessian_square_linear (L : E →L[ℝ] ℝ) (x u v : E) :
    fderiv ℝ (fderiv ℝ (fun y => (L y)^2)) x u v=2*L u*L v := by
  simp_rw [pow_two]
  rw [hessian_mul L L L.contDiff L.contDiff]
  simp only [hessian_linear,ContinuousLinearMap.fderiv,mul_zero,zero_add]
  ring

/-- Sum of the squared coordinates in a finite Euclidean block, minus its radius squared. -/
def blockExcess (i : ι) (r : ℝ) (x : ι × κ → ℝ) : ℝ :=
  (∑j : κ,(x (i,j))^2)-r^2

omit [DecidableEq ι] [DecidableEq κ] in
lemma blockExcess_contDiff (i : ι) (r : ℝ) : ContDiff ℝ 2 (blockExcess (κ := κ) i r) := by
  unfold blockExcess
  fun_prop

omit [DecidableEq ι] [DecidableEq κ] in
lemma blockExcess_hessian (i : ι) (r : ℝ) (x u : ι × κ → ℝ) :
    fderiv ℝ (fderiv ℝ (blockExcess i r)) x u u=2*(∑j : κ,(u (i,j))^2) := by
  change fderiv ℝ (fderiv ℝ (fun x : ι × κ → ℝ =>
    (∑j : κ,(x (i,j))^2)+(-r^2))) x u u=_
  rw [hessian_add _ _ (by fun_prop) contDiff_const]
  simp only [fderiv_fun_const,Pi.zero_apply,fderiv_zero,zero_apply,add_zero]
  rw [hessian_finset_sum _ _ (by intro j;fun_prop)]
  simp_rw [show (fun x : ι × κ → ℝ => (x (i,_))^2)=
    (fun x => (proj (R := ℝ) (i,_) x)^2) from rfl]
  simp_rw [hessian_square_linear]
  simp only [proj_apply,←pow_two,mul_assoc,←Finset.mul_sum]

/-- Convex smooth penalty whose zero set is a product of Euclidean balls. -/
def productBallBarrier (r : ℝ) (x : ι × κ → ℝ) : ℝ :=
  ∑i : ι,positiveBarrier (blockExcess i r x)

omit [DecidableEq ι] [DecidableEq κ] in
lemma productBallBarrier_contDiff (r : ℝ) :
    ContDiff ℝ 2 (productBallBarrier (ι := ι) (κ := κ) r) := by
  unfold productBallBarrier
  exact ContDiff.sum (fun i _ => positiveBarrier_contDiff.comp (blockExcess_contDiff i r))

omit [DecidableEq ι] [DecidableEq κ] in
lemma productBallBarrier_nonneg (r : ℝ) (x : ι × κ → ℝ) :
    0≤productBallBarrier r x := Finset.sum_nonneg (fun _ _ => positiveBarrier_nonneg _)

omit [DecidableEq ι] [DecidableEq κ] in
lemma productBallBarrier_eq_zero (r : ℝ) (x : ι × κ → ℝ) :
    productBallBarrier r x=0 ↔ ∀i,(∑j : κ,(x (i,j))^2)≤r^2 := by
  rw [productBallBarrier,Finset.sum_eq_zero_iff_of_nonneg (fun i _ => positiveBarrier_nonneg _)]
  simp only [Finset.mem_univ,true_implies,positiveBarrier_eq_zero,blockExcess,sub_nonpos]

omit [DecidableEq ι] [DecidableEq κ] in
lemma productBallBarrier_hessian_nonneg (r : ℝ) (x u : ι × κ → ℝ) :
    0≤fderiv ℝ (fderiv ℝ (productBallBarrier r)) x u u := by
  unfold productBallBarrier
  have hh (i : ι) : ContDiff ℝ 2 (fun y : ι × κ → ℝ => positiveBarrier (blockExcess i r y)) :=
    positiveBarrier_contDiff.comp (blockExcess_contDiff i r)
  rw [hessian_finset_sum _ _ hh]
  apply Finset.sum_nonneg
  intro i hi
  apply positiveBarrier_comp_hessian_nonneg _ (blockExcess_contDiff i r)
  rw [blockExcess_hessian]
  positivity

/-- A product of closed Euclidean balls in flattened coordinates. -/
def productBalls (r : ℝ) : Set (ι × κ → ℝ) :=
  {x | ∀i,(∑j : κ,(x (i,j))^2)≤r^2}

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
lemma productBalls_subset_box {r : ℝ} (hr : 0≤r) :
    productBalls (ι := ι) (κ := κ) r⊆Icc (fun _ => -r) (fun _ => r) := by
  intro x hx
  have hc (i : ι × κ) : -r≤x i ∧ x i≤r := by
    have h1 : (x i)^2≤∑j : κ,(x (i.1,j))^2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (x (i.1,j))) (Finset.mem_univ i.2)
    have h2 := hx i.1
    change _≤r^2 at h2
    constructor <;> nlinarith
  exact ⟨fun i => (hc i).1,fun i => (hc i).2⟩

omit [DecidableEq ι] [DecidableEq κ] in
lemma productBalls_eq_zeroSet {r : ℝ} (hr : 0≤r) :
    productBalls (ι := ι) (κ := κ) r=
      Icc (fun _ => -r) (fun _ => r)∩{x | productBallBarrier r x=0} := by
  ext x
  constructor
  · intro hx
    exact ⟨productBalls_subset_box hr hx,(productBallBarrier_eq_zero r x).mpr hx⟩
  · intro hx
    exact (productBallBarrier_eq_zero r x).mp hx.2

omit [DecidableEq ι] [DecidableEq κ] in
lemma productBalls_isCompact {r : ℝ} (hr : 0≤r) :
    IsCompact (productBalls (ι := ι) (κ := κ) r) := by
  rw [productBalls_eq_zeroSet hr]
  exact isCompact_Icc.inter_right (isClosed_eq (productBallBarrier_contDiff r).continuous continuous_const)

omit [DecidableEq ι] [DecidableEq κ] in
lemma productBalls_partition_pos {r : ℝ} (hr : 0<r)
    (H : (ι × κ → ℝ) → ℝ) (hH : Continuous H) :
    0<∫x in productBalls r,Real.exp (-H x) := by
  let d : ℝ := Fintype.card κ
  let ε : ℝ := r/(d+1)
  have hd : 0≤d := Nat.cast_nonneg _
  have hd1 : 0<d+1 := by positivity
  have hε : 0<ε := div_pos hr hd1
  have hεeq : (d+1)*ε=r := by dsimp only [ε];field_simp
  have hepsbound : d*ε^2≤r^2 := by
    rw [←hεeq]
    have h := mul_nonneg (show 0≤d^2+d+1 by positivity) (sq_nonneg ε)
    nlinarith
  have hsub : Icc (fun _ : ι × κ => -ε) (fun _ => ε)⊆productBalls r := by
    intro x hx i
    have hcoord (j : κ) : (x (i,j))^2≤ε^2 := by
      have h1 := hx.1 (i,j)
      have h2 := hx.2 (i,j)
      nlinarith
    have hs := Finset.sum_le_sum (fun j (_ : j∈(Finset.univ : Finset κ)) => hcoord j)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
    exact hs.trans hepsbound
  have hp := fintype_box_partition_pos (fun _ : ι × κ => -ε) (fun _ => ε)
    (fun _ => by linarith) H hH
  exact hp.trans_le (setIntegral_mono_set
    (hH.neg.rexp.continuousOn.integrableOn_compact (productBalls_isCompact hr.le))
    (ae_of_all _ (fun _ => (Real.exp_pos _).le)) (Eventually.of_forall hsub))

/-- Uniform curvature bounds on an enclosing box control the actual product-ball law. -/
theorem productBalls_variance_le {r : ℝ} (hr : 0<r)
    (H F G : (ι × κ → ℝ) → ℝ)
    (hH : ContDiff ℝ 2 H) (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    {c : ℝ} (hc : 0<c)
    (hcurv : ∀x∈Icc (fun _ => -r) (fun _ => r),∀w,
      c*(∑i,(w i)^2)≤fderiv ℝ (fderiv ℝ H) x w w)
    (hgrad : ∀x∈Icc (fun _ => -r) (fun _ => r),
      (∑i,(fderiv ℝ F x (Pi.single i 1))^2)≤G x) :
    _root_.ProbabilityTheory.variance F
        ((volume.restrict (productBalls r)).tilted (fun x => -H x))≤
      (∫ x,G x ∂((volume.restrict (productBalls r)).tilted (fun x => -H x)))/c := by
  have h := barrier_variance_le (fun _ : ι × κ => -r) (fun _ => r) (fun _ => by linarith)
    H F G (productBallBarrier r) hH hF hG (productBallBarrier_contDiff r)
    (productBallBarrier_nonneg r) (fun x _ w => productBallBarrier_hessian_nonneg r x w)
    hc hcurv hgrad (by
      rw [←productBalls_eq_zeroSet hr.le]
      exact productBalls_partition_pos hr H hH.continuous)
  rw [←productBalls_eq_zeroSet hr.le] at h
  exact h

end DomainRestriction

/-! ## Local regularity without changing the restricted law -/

omit [FiniteDimensional ℝ E] in
lemma contDiff_mul_of_tsupport {k : ℕ∞ω} (ψ H : E → ℝ) (hψ : ContDiff ℝ k ψ)
    (hH : ∀x∈tsupport ψ,ContDiffAt ℝ k H x) :
    ContDiff ℝ k (fun x => ψ x*H x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x∈tsupport ψ
  · exact hψ.contDiffAt.mul (hH x hx)
  · have he := notMem_tsupport_iff_eventuallyEq.mp hx
    have hc : ContDiffAt ℝ k (fun _ : E => (0:ℝ)) x := contDiffAt_const
    apply hc.congr_of_eventuallyEq
    filter_upwards [he] with y hy
    simp [hy]

lemma exists_contDiff_extension_ball {k : ℕ∞}
    (H : E → ℝ) {r R : ℝ} (hr : 0<r) (hrR : r<R)
    (hH : ∀x,‖x‖<R→ContDiffAt ℝ k H x) :
    ∃J : E → ℝ,ContDiff ℝ k J ∧ ∀x,‖x‖<r→J=ᶠ[𝓝 x] H := by
  let b : ContDiffBump (0:E) :=
    {rIn := r,rOut := (r+R)/2,rIn_pos := hr,rIn_lt_rOut := by linarith}
  refine ⟨fun x => b x*H x,?_,?_⟩
  · apply contDiff_mul_of_tsupport _ H b.contDiff
    intro x hx
    have hnorm : ‖x‖≤(r+R)/2 := by
      simpa only [b.tsupport_eq,Metric.mem_closedBall,dist_zero_right] using hx
    exact hH x (by linarith)
  · intro x hx
    have he := b.eventuallyEq_one_of_mem_ball (by simpa [b] using hx)
    filter_upwards [he] with y hy
    simp [hy]

/-- A probability tilt has a strictly positive real normalizer. -/
lemma integral_exp_pos_of_tilted_probability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ) [IsProbabilityMeasure (μ.tilted f)] :
    0<∫x,Real.exp (f x) ∂μ := by
  have hn : (∫x,Real.exp (f x) ∂μ)≠0 := by
    intro h
    have he : μ.tilted f=0 := by simp [Measure.tilted,h]
    have hm := measure_univ (μ := μ.tilted f)
    rw [he] at hm
    simp at hm
  exact lt_of_le_of_ne (integral_nonneg (fun _ => Real.exp_nonneg _)) hn.symm

lemma compact_tilted_probability {T : Type*} [TopologicalSpace T] [T2Space T] [MeasurableSpace T]
    [BorelSpace T] (μ : Measure T) [IsLocallyFiniteMeasure μ]
    (H : T → ℝ) (hH : Continuous H) {s : Set T} (hs : IsCompact s)
    (hZ : 0<∫x in s,Real.exp (-H x) ∂μ) :
    IsProbabilityMeasure ((μ.restrict s).tilted (fun x => -H x)) := by
  have : NeZero (μ.restrict s) := ⟨fun h => by simp only [h,integral_zero_measure,lt_self_iff_false] at hZ⟩
  exact isProbabilityMeasure_tilted (hH.neg.rexp.continuousOn.integrableOn_compact hs)

/-- Continuous observables on the compact integration domain have every moment
under its normalized tilt, including the zero-measure convention. -/
lemma memLp_tilted_compact {T : Type*} [TopologicalSpace T] [T2Space T]
    [MeasurableSpace T] [BorelSpace T] (μ : Measure T) (H F : T → ℝ)
    (hF : Continuous F) {s : Set T} (hs : IsCompact s) (p : ENNReal) :
    MemLp F p ((μ.restrict s).tilted H) := by
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn hF.continuousOn
  apply MemLp.of_bound hF.aestronglyMeasurable C
  filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem hs.measurableSet)] with x hx
  exact hC x hx

/-- Normalized compact expectations retain two parameter derivatives. -/
lemma contDiff_two_integral_tilted_compact (H f : E × T → ℝ)
    (hH : ContDiff ℝ 2 H) (hf : ContDiff ℝ 2 f) {s : Set T} (hs : IsCompact s)
    (hZ : ∀x,0<∫t in s,Real.exp (-H (x,t))) :
    ContDiff ℝ 2 (fun x => ∫t,f (x,t) ∂((volume.restrict s).tilted (fun t => -H (x,t)))) := by
  have he : (fun x => ∫t,f (x,t) ∂((volume.restrict s).tilted (fun t => -H (x,t))))=
      fun x => (∫t in s,f (x,t)*Real.exp (-H (x,t)))/(∫t in s,Real.exp (-H (x,t))) :=
    funext fun x => integral_tilted_neg _ _ _
  rw [he]
  exact (contDiff_two_integral_compact _ (hf.mul hH.neg.exp) hs).div
    (contDiff_two_integral_compact _ hH.neg.exp hs) (fun x => (hZ x).ne')

/-- Conditional variances are twice differentiable in the exterior parameter. -/
lemma contDiff_two_variance_tilted_compact (H : E × T → ℝ) (f : T → ℝ)
    (hH : ContDiff ℝ 2 H) (hf : ContDiff ℝ 2 f) {s : Set T} (hs : IsCompact s)
    (hZ : ∀x,0<∫t in s,Real.exp (-H (x,t))) :
    ContDiff ℝ 2 (fun x => _root_.ProbabilityTheory.variance f
      ((volume.restrict s).tilted (fun t => -H (x,t)))) := by
  have he : (fun x => _root_.ProbabilityTheory.variance f
      ((volume.restrict s).tilted (fun t => -H (x,t))))=
      fun x => (∫t,(f t)^2 ∂((volume.restrict s).tilted (fun t => -H (x,t))))-
        (∫t,f t ∂((volume.restrict s).tilted (fun t => -H (x,t))))^2 := by
    funext x
    have := compact_tilted_probability volume (fun t => H (x,t))
      (hH.continuous.comp (continuous_const.prodMk continuous_id)) hs (hZ x)
    exact _root_.ProbabilityTheory.variance_eq_sub (memLp_tilted_compact volume _ f hf.continuous hs 2)
  rw [he]
  exact (contDiff_two_integral_tilted_compact H (fun p => (f p.2)^2) hH
    ((hf.comp contDiff_snd).pow 2) hs hZ).sub
      ((contDiff_two_integral_tilted_compact H (fun p => f p.2) hH
        (hf.comp contDiff_snd) hs hZ).pow 2)

/-- Differentiation of a normalized compact marginal retains both the direct
observable derivative and the covariance with the Hamiltonian score. -/
lemma fderiv_integral_tilted_marked_compact (H F : E × T → ℝ)
    (hH : ContDiff ℝ 2 H) (hF : ContDiff ℝ 2 F) {s : Set T} (hs : IsCompact s)
    (hZ : ∀x,0<∫t in s,Real.exp (-H (x,t))) (x u : E) :
    fderiv ℝ (fun y => ∫t,F (y,t) ∂((volume.restrict s).tilted (fun t => -H (y,t)))) x u=
      (∫t,fderiv ℝ F (x,t) (u,0) ∂((volume.restrict s).tilted (fun t => -H (x,t))))-
      _root_.ProbabilityTheory.covariance (fun t => F (x,t)) (fun t => fderiv ℝ H (x,t) (u,0))
        ((volume.restrict s).tilted (fun t => -H (x,t))) := by
  let Z : E → ℝ := fun y => ∫t in s,Real.exp (-H (y,t))
  let N : E → ℝ := fun y => ∫t in s,F (y,t)*Real.exp (-H (y,t))
  have hZc : ContDiff ℝ 2 Z := contDiff_two_integral_compact _ hH.neg.exp hs
  have hNc : ContDiff ℝ 2 N := contDiff_two_integral_compact _ (hF.mul hH.neg.exp) hs
  have hZd : fderiv ℝ Z x u=-(∫t in s,fderiv ℝ H (x,t) (u,0)*Real.exp (-H (x,t))) := by
    rw [show fderiv ℝ Z x u=∫t in s,fderiv ℝ (fun p => Real.exp (-H p)) (x,t) (u,0) from
      fderiv_integral_compact_apply _ (hH.neg.exp.of_le (by norm_num)) x u hs]
    simp_rw [fderiv_exp (f := fun p => -H p) (hH.differentiable (by norm_num) _).neg,
      fderiv_fun_neg,smul_apply,neg_apply,smul_eq_mul,mul_neg,mul_comm (Real.exp _)]
    exact integral_neg _
  have hdf : Continuous (fun t => fderiv ℝ F (x,t) (u,0)) := by
    have hh := hF.continuous_fderiv (by norm_num)
    fun_prop
  have hdh : Continuous (fun t => fderiv ℝ H (x,t) (u,0)) := by
    have hh := hH.continuous_fderiv (by norm_num)
    fun_prop
  have hfx : Continuous (fun t => F (x,t)) := hF.continuous.comp (continuous_const.prodMk continuous_id)
  have hex : Continuous (fun t => Real.exp (-H (x,t))) := hH.neg.exp.continuous.comp (continuous_const.prodMk continuous_id)
  have hNd : fderiv ℝ N x u=
      (∫t in s,fderiv ℝ F (x,t) (u,0)*Real.exp (-H (x,t)))-
      (∫t in s,F (x,t)*fderiv ℝ H (x,t) (u,0)*Real.exp (-H (x,t))) := by
    rw [show fderiv ℝ N x u=∫t in s,fderiv ℝ (fun p => F p*Real.exp (-H p)) (x,t) (u,0) from
      fderiv_integral_compact_apply _ ((hF.mul hH.neg.exp).of_le (by norm_num)) x u hs]
    simp_rw [fderiv_fun_mul (hF.differentiable (by norm_num) _) (hH.neg.exp.differentiable (by norm_num) _),
      add_apply,smul_apply,smul_eq_mul,
      fderiv_exp (f := fun p => -H p) (hH.differentiable (by norm_num) _).neg,
      fderiv_fun_neg,smul_apply,neg_apply,smul_eq_mul]
    rw [←integral_sub (f := fun t => fderiv ℝ F (x,t) (u,0)*Real.exp (-H (x,t)))
      (g := fun t => F (x,t)*fderiv ℝ H (x,t) (u,0)*Real.exp (-H (x,t)))
      ((hdf.mul hex).continuousOn.integrableOn_compact hs)
      (((hfx.mul hdh).mul hex).continuousOn.integrableOn_compact hs)]
    apply integral_congr_ae
    exact ae_of_all _ (fun t => by ring)
  have he : (fun y => ∫t,F (y,t) ∂((volume.restrict s).tilted (fun t => -H (y,t))))=
      fun y => N y/Z y := funext fun y => integral_tilted_neg _ _ _
  rw [he]
  have hi := (hasDerivAt_inv (hZ x).ne').comp_hasFDerivAt x
    (hZc.differentiable (by norm_num) x).hasFDerivAt
  have hd := congrArg (fun L : E →L[ℝ] ℝ => L u)
    (((hNc.differentiable (by norm_num) x).hasFDerivAt).mul hi).fderiv
  change fderiv ℝ (fun y => N y*(Z y)⁻¹) x u=_ at hd
  simp only [add_apply,smul_apply,smul_eq_mul] at hd
  simp only [div_eq_mul_inv]
  rw [hd,hNd,hZd]
  have := compact_tilted_probability volume (fun t => H (x,t))
    (hH.continuous.comp (continuous_const.prodMk continuous_id)) hs (hZ x)
  rw [_root_.ProbabilityTheory.covariance_eq_sub
    (memLp_tilted_compact volume _ _ hfx hs 2)
    (memLp_tilted_compact volume _ _ hdh hs 2)]
  simp_rw [integral_tilted_neg]
  dsimp only [N,Z,Pi.mul_apply,Function.comp_def]
  field_simp [(hZ x).ne']
  ring

/-- Differentiating an exact normalized compact marginal gives the covariance
with the negative Hamiltonian score. The observable is independent of the
exterior parameter. -/
lemma fderiv_integral_tilted_compact (H : E × T → ℝ) (f : T → ℝ)
    (hH : ContDiff ℝ 2 H) (hf : ContDiff ℝ 2 f) {s : Set T} (hs : IsCompact s)
    (hZ : ∀x,0<∫t in s,Real.exp (-H (x,t))) (x u : E) :
    fderiv ℝ (fun y => ∫t,f t ∂((volume.restrict s).tilted (fun t => -H (y,t)))) x u=
      -_root_.ProbabilityTheory.covariance f (fun t => fderiv ℝ H (x,t) (u,0))
        ((volume.restrict s).tilted (fun t => -H (x,t))) := by
  have h := fderiv_integral_tilted_marked_compact H (fun p => f p.2) hH (hf.comp contDiff_snd) hs hZ x u
  have hz (t : T) : fderiv ℝ (fun p : E × T => f p.2) (x,t) (u,0)=0 := by
    have hd := ((hf.differentiable (by norm_num) t).hasFDerivAt.comp (x,t)
      (hasFDerivAt_snd (𝕜 := ℝ) (p := (x,t)))).fderiv
    change fderiv ℝ (fun p : E × T => f p.2) (x,t)=_ at hd
    rw [hd]
    simp
  simpa only [hz,integral_zero,zero_sub] using h

/-! ## Conditional scores on convex compact domains -/

/-- Mixed score covariance equals the expected action Hessian minus the
Hessian of the exact logarithmic marginal. -/
lemma covariance_score_eq_hessian_sub_marginal (H : E × T → ℝ)
    (hH : ContDiff ℝ 2 H) {s : Set T} (hs : IsCompact s)
    (hZ : ∀x,0<∫t in s,Real.exp (-H (x,t))) (x u v : E) :
    _root_.ProbabilityTheory.covariance (fun t => fderiv ℝ H (x,t) (u,0))
        (fun t => fderiv ℝ H (x,t) (v,0))
        ((volume.restrict s).tilted (fun t => -H (x,t)))=
      (∫t,fderiv ℝ (fderiv ℝ H) (x,t) (u,0) (v,0)
        ∂((volume.restrict s).tilted (fun t => -H (x,t))))-
      fderiv ℝ (fderiv ℝ (fun y => -Real.log (∫t in s,Real.exp (-H (y,t))))) x u v := by
  have hscore (w : E) : Continuous (fun t => fderiv ℝ H (x,t) (w,0)) := by
    have hh := hH.continuous_fderiv (by norm_num)
    fun_prop
  have hhess : Continuous (fun t => fderiv ℝ (fderiv ℝ H) (x,t) (u,0) (v,0)) := by
    have hh := (hH.fderiv_right (show (1:ℕ∞ω)+1≤2 by norm_num)).continuous_fderiv (by norm_num)
    fun_prop
  have hHc : Continuous (fun t => H (x,t)) := hH.continuous.comp (continuous_const.prodMk continuous_id)
  have h1 : IntegrableOn (fun t => (fderiv ℝ H (x,t) (u,0)*fderiv ℝ H (x,t) (v,0))*Real.exp (-H (x,t))) s :=
    (((hscore u).mul (hscore v)).mul hHc.neg.rexp).continuousOn.integrableOn_compact (μ := volume) hs
  have h2 : IntegrableOn (fun t => fderiv ℝ (fderiv ℝ H) (x,t) (u,0) (v,0)*Real.exp (-H (x,t))) s :=
    (hhess.mul hHc.neg.rexp).continuousOn.integrableOn_compact (μ := volume) hs
  have := compact_tilted_probability volume _ hHc hs (hZ x)
  rw [_root_.ProbabilityTheory.covariance_eq_sub
    (memLp_tilted_compact volume _ _ (hscore u) hs 2)
    (memLp_tilted_compact volume _ _ (hscore v) hs 2),
    integral_tilted_neg,integral_tilted_neg,integral_tilted_neg,integral_tilted_neg,
    hessian_log_integral_compact H hH hs hZ]
  simp_rw [sub_mul]
  rw [integral_sub h1 h2]
  simp only [Pi.mul_apply]
  field_simp [(hZ x).ne']
  ring

lemma variance_score_eq_hessian_sub_marginal (H : E × T → ℝ)
    (hH : ContDiff ℝ 2 H) {s : Set T} (hs : IsCompact s)
    (hZ : ∀x,0<∫t in s,Real.exp (-H (x,t))) (x u : E) :
    _root_.ProbabilityTheory.variance (fun t => fderiv ℝ H (x,t) (u,0))
        ((volume.restrict s).tilted (fun t => -H (x,t)))=
      (∫t,fderiv ℝ (fderiv ℝ H) (x,t) (u,0) (u,0)
        ∂((volume.restrict s).tilted (fun t => -H (x,t))))-
      fderiv ℝ (fderiv ℝ (fun y => -Real.log (∫t in s,Real.exp (-H (y,t))))) x u u := by
  have hscore : Continuous (fun t => fderiv ℝ H (x,t) (u,0)) := by
    have hh := hH.continuous_fderiv (by norm_num)
    fun_prop
  have h := covariance_score_eq_hessian_sub_marginal H hH hs hZ x u u
  rw [_root_.ProbabilityTheory.covariance_self hscore.aemeasurable] at h
  exact h

section ConditionalScores
variable {ι : Type*} [Fintype ι]

lemma variance_score_box_le (a b : ι → ℝ) (hab : ∀i,a i<b i)
    (H : E × (ι → ℝ) → ℝ) (hH : ContDiff ℝ 2 H)
    (y : E) {c : ℝ} (hc : 0<c)
    (hfull : ∀x∈Icc a b,∀v,0≤fderiv ℝ (fderiv ℝ H) (y,x) v v)
    (hinner : ∀x∈Icc a b,∀w,
      c*(∑i,(w i)^2)≤fderiv ℝ (fderiv ℝ H) (y,x) (0,w) (0,w)) (u : E) :
    _root_.ProbabilityTheory.variance (fun x => fderiv ℝ H (y,x) (u,0))
        ((volume.restrict (Icc a b)).tilted (fun x => -H (y,x)))≤
      ∫x,fderiv ℝ (fderiv ℝ H) (y,x) (u,0) (u,0)
        ∂((volume.restrict (Icc a b)).tilted (fun x => -H (y,x))) := by
  classical
  rw [variance_score_eq_hessian_sub_marginal H hH isCompact_Icc
    (fun y => fintype_box_partition_pos a b hab _ (by fun_prop))]
  exact sub_le_self _ (fintype_box_log_marginal_hessian_nonneg a b hab H hH y hc hfull hinner u)

/-- Convex inner penalties preserve the conditional score covariance bound
when their limit restricts the original domain. -/
lemma variance_score_barrier_le (a b : ι → ℝ) (hab : ∀i,a i<b i)
    (H : E × (ι → ℝ) → ℝ) (B : (ι → ℝ) → ℝ)
    (hH : ContDiff ℝ 2 H) (hB : ContDiff ℝ 2 B)
    (hB0 : ∀x,0≤B x) (hBc : ∀x∈Icc a b,∀w,0≤fderiv ℝ (fderiv ℝ B) x w w)
    (y : E) {c : ℝ} (hc : 0<c)
    (hfull : ∀x∈Icc a b,∀v,0≤fderiv ℝ (fderiv ℝ H) (y,x) v v)
    (hinner : ∀x∈Icc a b,∀w,
      c*(∑i,(w i)^2)≤fderiv ℝ (fderiv ℝ H) (y,x) (0,w) (0,w))
    (hZ : 0<∫x in Icc a b∩{x | B x=0},Real.exp (-H (y,x))) (u : E) :
    _root_.ProbabilityTheory.variance (fun x => fderiv ℝ H (y,x) (u,0))
        ((volume.restrict (Icc a b∩{x | B x=0})).tilted (fun x => -H (y,x)))≤
      ∫x,fderiv ℝ (fderiv ℝ H) (y,x) (u,0) (u,0)
        ∂((volume.restrict (Icc a b∩{x | B x=0})).tilted (fun x => -H (y,x))) := by
  classical
  let J : ℕ → E × (ι → ℝ) → ℝ := fun k p => H p+(k:ℝ)*B p.2
  have hB' : ContDiff ℝ 2 (fun p : E × (ι → ℝ) => B p.2) := hB.comp contDiff_snd
  have hJ (k : ℕ) : ContDiff ℝ 2 (J k) := hH.add (contDiff_const.mul hB')
  have hj (k : ℕ) (p v w : E × (ι → ℝ)) :
      fderiv ℝ (fderiv ℝ (J k)) p v w=
        fderiv ℝ (fderiv ℝ H) p v w+(k:ℝ)*fderiv ℝ (fderiv ℝ B) p.2 v.2 w.2 := by
    dsimp only [J]
    rw [hessian_add H _ hH (contDiff_const.mul hB'),hessian_const_mul _ _ hB']
    change _+_*(fderiv ℝ (fderiv ℝ (fun p => B (snd ℝ E (ι → ℝ) p))) p v w)=_
    rw [hessian_comp_linear_apply B hB]
    rfl
  have hd (k : ℕ) (x : ι → ℝ) : fderiv ℝ (J k) (y,x) (u,0)=fderiv ℝ H (y,x) (u,0) := by
    dsimp only [J]
    rw [fderiv_fun_add (hH.differentiable (by norm_num) _)
      ((hB'.differentiable (by norm_num) _).const_mul _),add_apply,
      fderiv_const_mul (hB'.differentiable (by norm_num) _),smul_apply,smul_eq_mul]
    change _+_*(fderiv ℝ (fun p => B (snd ℝ E (ι → ℝ) p)) (y,x) (u,0))=_
    rw [fderiv_comp_linear_apply B (hB.of_le (by norm_num))]
    simp
  have hscore : Continuous (fun x => fderiv ℝ H (y,x) (u,0)) := by
    have hh := hH.continuous_fderiv (by norm_num)
    fun_prop
  have hhess : Continuous (fun x => fderiv ℝ (fderiv ℝ H) (y,x) (u,0) (u,0)) := by
    have hh := (hH.fderiv_right (show (1:ℕ∞ω)+1≤2 by norm_num)).continuous_fderiv (by norm_num)
    fun_prop
  have hbound (k : ℕ) := variance_score_box_le a b hab (J k) (hJ k) y hc
    (by
      intro x hx v
      rw [hj]
      exact add_nonneg (hfull x hx v) (mul_nonneg (Nat.cast_nonneg k) (hBc x hx v.2)))
    (by
      intro x hx w
      rw [hj]
      exact (hinner x hx w).trans
        (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) (hBc x hx w)))) u
  simp_rw [hd,hj] at hbound
  simp only [map_zero,mul_zero,add_zero] at hbound
  have hs : IsCompact (Icc a b∩{x | B x=0}) :=
    isCompact_Icc.inter_right (isClosed_eq hB.continuous continuous_const)
  rw [variance_tilted_compact volume (fun x => H (y,x)) _ (by fun_prop) hscore hs hZ.ne',
    integral_tilted_neg]
  have hI (f : (ι → ℝ) → ℝ) (hf : Continuous f) :=
    tendsto_compact_barrier_integral (fun x => H (y,x)) f B (by fun_prop) hf
      hB.continuous hB0 (isCompact_Icc (a := a) (b := b))
  have hzlim := hI (fun _ => 1) continuous_const
  simp only [one_mul] at hzlim
  have hvar := ((hI (fun x => (fderiv ℝ H (y,x) (u,0))^2) (hscore.pow 2)).div hzlim hZ.ne').sub
    (((hI _ hscore).div hzlim hZ.ne').pow 2)
  have hrhs := (hI _ hhess).div hzlim hZ.ne'
  apply le_of_tendsto_of_tendsto' hvar hrhs
  intro k
  simpa only [variance_tilted_compact volume (fun x => J k (y,x)) _
      ((hJ k).continuous.comp (continuous_const.prodMk continuous_id)) hscore isCompact_Icc
      (fintype_box_partition_pos a b hab _ (by fun_prop)).ne',
    integral_tilted_neg,J,Pi.div_apply] using hbound k

variable {κ : Type*} [Fintype κ]

/-- Conditional score covariance on the original product of Euclidean balls,
obtained by convex penalization of the enclosing box. -/
lemma variance_score_productBalls_le {r : ℝ} (hr : 0<r)
    (H : E × (ι × κ → ℝ) → ℝ) (hH : ContDiff ℝ 2 H)
    (y : E) {c : ℝ} (hc : 0<c)
    (hfull : ∀x∈Icc (fun _ => -r) (fun _ => r),∀v,0≤fderiv ℝ (fderiv ℝ H) (y,x) v v)
    (hinner : ∀x∈Icc (fun _ => -r) (fun _ => r),∀w,
      c*(∑i,(w i)^2)≤fderiv ℝ (fderiv ℝ H) (y,x) (0,w) (0,w)) (u : E) :
    _root_.ProbabilityTheory.variance (fun x => fderiv ℝ H (y,x) (u,0))
        ((volume.restrict (productBalls r)).tilted (fun x => -H (y,x)))≤
      ∫x,fderiv ℝ (fderiv ℝ H) (y,x) (u,0) (u,0)
        ∂((volume.restrict (productBalls r)).tilted (fun x => -H (y,x))) := by
  classical
  have h := variance_score_barrier_le (fun _ : ι × κ => -r) (fun _ => r) (fun _ => by linarith)
    H (productBallBarrier r) hH (productBallBarrier_contDiff r)
    (productBallBarrier_nonneg r) (fun x _ w => productBallBarrier_hessian_nonneg r x w)
    y hc hfull hinner (by
      rw [←productBalls_eq_zeroSet hr.le]
      exact productBalls_partition_pos hr _ (by fun_prop)) u
  rwa [←productBalls_eq_zeroSet hr.le] at h


/-- An upper parameter Hessian bound controls the conditional score variance
without differentiating the score twice. -/
lemma variance_score_productBalls_le_const {r : ℝ} (hr : 0<r)
    (H : E × (ι × κ → ℝ) → ℝ) (hH : ContDiff ℝ 2 H)
    (y : E) {c : ℝ} (hc : 0<c)
    (hfull : ∀x∈Icc (fun _ => -r) (fun _ => r),∀v,0≤fderiv ℝ (fderiv ℝ H) (y,x) v v)
    (hinner : ∀x∈Icc (fun _ => -r) (fun _ => r),∀w,
      c*(∑i,(w i)^2)≤fderiv ℝ (fderiv ℝ H) (y,x) (0,w) (0,w))
    (u : E) {C : ℝ}
    (hupper : ∀x∈productBalls r,fderiv ℝ (fderiv ℝ H) (y,x) (u,0) (u,0)≤C) :
    _root_.ProbabilityTheory.variance (fun x => fderiv ℝ H (y,x) (u,0))
        ((volume.restrict (productBalls r)).tilted (fun x => -H (y,x)))≤C := by
  have hs := productBalls_isCompact (ι := ι) (κ := κ) hr.le
  have := compact_tilted_probability volume (fun x => H (y,x)) (by fun_prop) hs
    (productBalls_partition_pos hr _ (by fun_prop))
  have hhess : Continuous (fun x => fderiv ℝ (fderiv ℝ H) (y,x) (u,0) (u,0)) := by
    have hh := (hH.fderiv_right (show (1:ℕ∞ω)+1≤2 by norm_num)).continuous_fderiv (by norm_num)
    fun_prop
  refine (variance_score_productBalls_le hr H hH y hc hfull hinner u).trans ?_
  calc
    _≤∫_x,C ∂((volume.restrict (productBalls r)).tilted (fun x => -H (y,x))) := by
      apply integral_mono_ae
        ((memLp_tilted_compact volume _ _ hhess hs 1).integrable (by norm_num)) (integrable_const C)
      filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le
        (ae_restrict_mem hs.measurableSet)] with x hx
      exact hupper x hx
    _=C := by simp

/-- Conditional means have a dimension-independent directional response bound
in terms of the conditional variance of the observable. -/
lemma fderiv_integral_tilted_productBalls_sq_le {r : ℝ} (hr : 0<r)
    (H : E × (ι × κ → ℝ) → ℝ) (f : (ι × κ → ℝ) → ℝ)
    (hH : ContDiff ℝ 2 H) (hf : ContDiff ℝ 2 f)
    (y : E) {c : ℝ} (hc : 0<c)
    (hfull : ∀x∈Icc (fun _ => -r) (fun _ => r),∀v,0≤fderiv ℝ (fderiv ℝ H) (y,x) v v)
    (hinner : ∀x∈Icc (fun _ => -r) (fun _ => r),∀w,
      c*(∑i,(w i)^2)≤fderiv ℝ (fderiv ℝ H) (y,x) (0,w) (0,w))
    (u : E) {C : ℝ}
    (hupper : ∀x∈productBalls r,fderiv ℝ (fderiv ℝ H) (y,x) (u,0) (u,0)≤C) :
    (fderiv ℝ (fun z => ∫x,f x ∂((volume.restrict (productBalls r)).tilted
      (fun x => -H (z,x)))) y u)^2≤
      C*_root_.ProbabilityTheory.variance f
        ((volume.restrict (productBalls r)).tilted (fun x => -H (y,x))) := by
  have hs := productBalls_isCompact (ι := ι) (κ := κ) hr.le
  rw [fderiv_integral_tilted_compact H f hH hf hs
    (fun y => productBalls_partition_pos hr _ (by fun_prop)),neg_sq]
  have hscore : Continuous (fun x => fderiv ℝ H (y,x) (u,0)) := by
    have hh := hH.continuous_fderiv (by norm_num)
    fun_prop
  have hcs := ConditionalMoments.covariance_sq_le_variance_mul
    (memLp_tilted_compact volume (fun x => -H (y,x)) f hf.continuous hs 2)
    (memLp_tilted_compact volume (fun x => -H (y,x)) _ hscore hs 2)
  exact hcs.trans (by
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left
      (variance_score_productBalls_le_const hr H hH y hc hfull hinner u hupper)
      (_root_.ProbabilityTheory.variance_nonneg _ _))

end ConditionalScores

section LocalDomain

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] in
lemma norm_le_of_mem_symmetric_box {r : ℝ} (hr : 0≤r) {x : ι → ℝ}
    (hx : x∈Icc (fun _ => -r) (fun _ => r)) : ‖x‖≤r := by
  rw [pi_norm_le_iff_of_nonneg hr]
  intro i
  exact abs_le.mpr ⟨hx.1 i,hx.2 i⟩

/-- Local smoothness around the enclosing box suffices for the product-ball variance bound. -/
theorem productBalls_variance_le_of_local {r R : ℝ} (hr : 0<r) (hrR : r<R)
    (H F G : (ι × κ → ℝ) → ℝ)
    (hH : ∀x,‖x‖<R→ContDiffAt ℝ 2 H x) (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    {c : ℝ} (hc : 0<c)
    (hcurv : ∀x∈Icc (fun _ => -r) (fun _ => r),∀w,
      c*(∑i,(w i)^2)≤fderiv ℝ (fderiv ℝ H) x w w)
    (hgrad : ∀x∈Icc (fun _ => -r) (fun _ => r),
      (∑i,(fderiv ℝ F x (Pi.single i 1))^2)≤G x) :
    _root_.ProbabilityTheory.variance F
        ((volume.restrict (productBalls r)).tilted (fun x => -H x))≤
      (∫ x,G x ∂((volume.restrict (productBalls r)).tilted (fun x => -H x)))/c := by
  obtain ⟨J,hJ,hJeq⟩ := exists_contDiff_extension_ball H
    (r := (r+R)/2) (R := R) (by linarith) (by linarith) hH
  have heq (x : ι × κ → ℝ) (hx : x∈Icc (fun _ => -r) (fun _ => r)) : J=ᶠ[𝓝 x] H :=
    hJeq x ((norm_le_of_mem_symmetric_box hr.le hx).trans_lt (by linarith))
  have hμ : (volume.restrict (productBalls r)).tilted (fun x => -J x)=
      (volume.restrict (productBalls r)).tilted (fun x => -H x) := by
    apply tilted_congr
    filter_upwards [ae_restrict_mem (productBalls_isCompact hr.le).measurableSet] with x hx
    exact congrArg Neg.neg (heq x (productBalls_subset_box hr.le hx)).self_of_nhds
  have hv := productBalls_variance_le hr J F G hJ hF hG hc
    (by
      intro x hx w
      rw [(heq x hx).fderiv.fderiv_eq]
      exact hcurv x hx w) hgrad
  rwa [hμ] at hv

end LocalDomain

/-! ## Euclidean block coordinates and normalized transport -/

section BlockCoordinates

open scoped ENNReal

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

lemma volume_preserving_curry :
    MeasurePreserving (MeasurableEquiv.curry ι κ ℝ) := by
  have h : MeasurePreserving (MeasurableEquiv.curry ι κ ℝ).symm := by
    refine ⟨(MeasurableEquiv.curry ι κ ℝ).symm.measurable,?_⟩
    apply (Measure.pi_eq (μ := fun _ : ι × κ => (volume : Measure ℝ)) ?_).symm
    intro s hs
    rw [Measure.map_apply (MeasurableEquiv.curry ι κ ℝ).symm.measurable (MeasurableSet.univ_pi hs)]
    have he : (MeasurableEquiv.curry ι κ ℝ).symm ⁻¹' univ.pi s=
        univ.pi (fun i : ι => univ.pi (fun j : κ => s (i,j))) := by
      ext x
      simp [MeasurableEquiv.coe_curry_symm,Prod.forall]
    rw [he,volume_pi_pi]
    simp only [volume_pi_pi]
    rw [Fintype.prod_prod_type]
  exact h.symm

/-- Flattened real coordinates and a finite product of Euclidean blocks. -/
def blockCoordinates : (ι × κ → ℝ) ≃L[ℝ] (ι → EuclideanSpace ℝ κ) :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun x i => WithLp.toLp 2 (fun j => x (i,j))
    invFun := fun A p => A p.1 p.2
    left_inv := by intro x;ext p;rfl
    right_inv := by intro A;funext i;ext j;rfl
    map_add' := by intro x y;funext i;ext j;rfl
    map_smul' := by intro r x;funext i;ext j;rfl }

@[simp] lemma blockCoordinates_apply (x : ι × κ → ℝ) (i : ι) (j : κ) :
    blockCoordinates x i j=x (i,j) := rfl

lemma volume_preserving_blockCoordinates :
    MeasurePreserving (blockCoordinates (ι := ι) (κ := κ)) := by
  have hc := volume_preserving_curry (ι := ι) (κ := κ)
  have hb := volume_preserving_pi (ι := ι) (fun _ => PiLp.volume_preserving_toLp κ)
  exact hb.comp hc

lemma blockCoordinates_norm_square (x : ι × κ → ℝ) :
    (∑i : ι,‖blockCoordinates x i‖^2)=∑p : ι × κ,(x p)^2 := by
  simp only [EuclideanSpace.real_norm_sq_eq,blockCoordinates_apply,Fintype.sum_prod_type]

lemma blockCoordinates_preimage_closedBall {r : ℝ} (hr : 0≤r) :
    (blockCoordinates (ι := ι) (κ := κ)) ⁻¹' Metric.closedBall 0 r=productBalls r := by
  ext x
  simp only [mem_preimage,Metric.mem_closedBall,dist_zero_right,productBalls,mem_ofPred_eq]
  rw [pi_norm_le_iff_of_nonneg hr]
  apply forall_congr'
  intro i
  rw [←sq_le_sq₀ (norm_nonneg _) hr,EuclideanSpace.real_norm_sq_eq]
  rfl

lemma integral_blockCoordinates (f : (ι → EuclideanSpace ℝ κ) → ℝ)
    {r : ℝ} (hr : 0≤r) :
    (∫x in productBalls r,f (blockCoordinates x))=∫A in Metric.closedBall 0 r,f A := by
  have h := volume_preserving_blockCoordinates (ι := ι) (κ := κ)
  have hm : MeasurableEmbedding (blockCoordinates (ι := ι) (κ := κ)) :=
    blockCoordinates.toHomeomorph.measurableEmbedding
  have hh := h.setIntegral_preimage_emb hm f (Metric.closedBall 0 r)
  rw [blockCoordinates_preimage_closedBall hr] at hh
  exact hh

lemma volume_restrict_closedBall_eq_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] (x : E) {r : ℝ} (hr : r≠0) :
    volume.restrict (Metric.closedBall x r)=volume.restrict (Metric.ball x r) := by
  apply Measure.restrict_congr_set
  rw [ae_eq_set]
  constructor
  · rw [Metric.closedBall_sdiff_ball]
    exact Measure.addHaar_sphere_of_ne_zero volume x hr
  · rw [sdiff_eq_empty.mpr Metric.ball_subset_closedBall,measure_empty]

lemma integral_tilted_comp_equiv {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (e : S ≃ᵐ T) {μ : Measure S} {ν : Measure T} (he : MeasurePreserving e μ ν)
    (H F : T → ℝ) :
    (∫x,F (e x) ∂(μ.tilted (fun x => -H (e x))))=
      ∫y,F y ∂(ν.tilted (fun y => -H y)) := by
  rw [integral_tilted_neg,integral_tilted_neg]
  have h1 := he.integral_comp e.measurableEmbedding (fun y => F y*Real.exp (-H y))
  have h2 := he.integral_comp e.measurableEmbedding (fun y => Real.exp (-H y))
  rw [h1,h2]

lemma variance_tilted_comp_equiv {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (e : S ≃ᵐ T) {μ : Measure S} {ν : Measure T} (he : MeasurePreserving e μ ν)
    (H F : T → ℝ) (hF : Measurable F) :
    _root_.ProbabilityTheory.variance (fun x => F (e x)) (μ.tilted (fun x => -H (e x)))=
      _root_.ProbabilityTheory.variance F (ν.tilted (fun y => -H y)) := by
  have hcomp : Measurable (fun x => F (e x)) := hF.comp e.measurable
  rw [_root_.ProbabilityTheory.variance_eq_integral hcomp.aemeasurable,
    _root_.ProbabilityTheory.variance_eq_integral hF.aemeasurable,
    integral_tilted_comp_equiv e he H F]
  exact integral_tilted_comp_equiv e he H
    (fun y => (F y-(∫z,F z ∂ν.tilted (fun z => -H z)))^2)

export Mettapedia.ProbabilityTheory.ConditionalMoments
  (measurePreserving_tilted_embedding measurePreserving_tilted_equiv)

lemma blockCoordinates_restrict {r : ℝ} (hr : 0≤r) :
    MeasurePreserving (blockCoordinates (ι := ι) (κ := κ))
      (volume.restrict (productBalls r)) (volume.restrict (Metric.closedBall 0 r)) := by
  have h := volume_preserving_blockCoordinates (ι := ι) (κ := κ)
  have hm : MeasurableEmbedding (blockCoordinates (ι := ι) (κ := κ)) :=
    blockCoordinates.toHomeomorph.measurableEmbedding
  have hh := h.restrict_preimage_emb hm (Metric.closedBall 0 r)
  rw [blockCoordinates_preimage_closedBall hr] at hh
  exact hh

lemma integral_blockCoordinates_tilted (H F : (ι → EuclideanSpace ℝ κ) → ℝ)
    {r : ℝ} (hr : 0≤r) :
    (∫x,F (blockCoordinates x)
      ∂((volume.restrict (productBalls r)).tilted (fun x => -H (blockCoordinates x))))=
      ∫y,F y ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun y => -H y)) :=
  integral_tilted_comp_equiv (blockCoordinates.toHomeomorph.toMeasurableEquiv)
    (blockCoordinates_restrict hr) H F

lemma variance_blockCoordinates_tilted (H F : (ι → EuclideanSpace ℝ κ) → ℝ)
    (hF : Measurable F) {r : ℝ} (hr : 0≤r) :
    _root_.ProbabilityTheory.variance (fun x => F (blockCoordinates x))
      ((volume.restrict (productBalls r)).tilted (fun x => -H (blockCoordinates x)))=
      _root_.ProbabilityTheory.variance F
        ((volume.restrict (Metric.closedBall 0 r)).tilted (fun y => -H y)) :=
  variance_tilted_comp_equiv (blockCoordinates.toHomeomorph.toMeasurableEquiv)
    (blockCoordinates_restrict hr) H F hF

lemma blockCoordinates_norm_le (x : ι × Fin 3 → ℝ) : ‖blockCoordinates x‖≤2*‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have he := EuclideanSpace.real_norm_sq_eq (blockCoordinates x i)
  simp only [blockCoordinates_apply] at he
  have hs : (∑j : Fin 3,(x (i,j))^2)≤3*‖x‖^2 := by
    have hc (j : Fin 3) : (x (i,j))^2≤‖x‖^2 := by
      have h := norm_le_pi_norm x (i,j)
      rw [Real.norm_eq_abs] at h
      rw [←sq_abs (x (i,j))]
      exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg x)).mpr h
    have h := Finset.sum_le_sum (fun j (_ : j∈(Finset.univ : Finset (Fin 3))) => hc j)
    simpa using h
  nlinarith [norm_nonneg (blockCoordinates x i),norm_nonneg x]

/-- Conditional score variance in Euclidean block coordinates. -/
lemma euclideanBlock_score_variance_le {r : ℝ} (hr : 0<r)
    (H : E × (ι → EuclideanSpace ℝ (Fin 3)) → ℝ) (hH : ContDiff ℝ 2 H)
    (y : E) {c : ℝ} (hc : 0<c)
    (hfull : ∀x,‖x‖≤2*r→∀v,0≤fderiv ℝ (fderiv ℝ H) (y,x) v v)
    (hinner : ∀x,‖x‖≤2*r→∀w,
      c*(∑i,‖w i‖^2)≤fderiv ℝ (fderiv ℝ H) (y,x) (0,w) (0,w))
    (u : E) {C : ℝ}
    (hupper : ∀x,‖x‖≤r→fderiv ℝ (fderiv ℝ H) (y,x) (u,0) (u,0)≤C) :
    _root_.ProbabilityTheory.variance (fun x => fderiv ℝ H (y,x) (u,0))
        ((volume.restrict (Metric.ball 0 r)).tilted (fun x => -H (y,x)))≤C := by
  classical
  let A := blockCoordinates (ι := ι) (κ := Fin 3)
  let P : E × (ι × Fin 3 → ℝ) →L[ℝ] E × (ι → EuclideanSpace ℝ (Fin 3)) :=
    (fst ℝ E _).prod (A.toContinuousLinearMap.comp (snd ℝ E _))
  have hnorm (x : ι × Fin 3 → ℝ) (hx : x∈Icc (fun _ => -r) (fun _ => r)) : ‖A x‖≤2*r :=
    (blockCoordinates_norm_le x).trans
      (mul_le_mul_of_nonneg_left (norm_le_of_mem_symmetric_box hr.le hx) (by norm_num))
  have h := variance_score_productBalls_le_const hr (fun p => H (P p)) (hH.comp P.contDiff) y hc
    (by
      intro x hx v
      rw [hessian_comp_linear_apply H hH]
      exact hfull (A x) (hnorm x hx) (P v))
    (by
      intro x hx w
      rw [hessian_comp_linear_apply H hH]
      change c*(∑i,(w i)^2)≤fderiv ℝ (fderiv ℝ H) (y,A x) (0,A w) (0,A w)
      have hh := hinner (A x) (hnorm x hx) (A w)
      simpa only [A,blockCoordinates_norm_square] using hh) u
    (C := C) (by
      intro x hx
      rw [hessian_comp_linear_apply H hH]
      have hn : ‖A x‖≤r := by
        have hh : A x∈Metric.closedBall 0 r := by
          rw [←mem_preimage,blockCoordinates_preimage_closedBall hr.le]
          exact hx
        simpa only [Metric.mem_closedBall,dist_zero_right] using hh
      change fderiv ℝ (fderiv ℝ H) (y,A x) (u,A 0) (u,A 0)≤C
      simpa only [map_zero] using hupper (A x) hn)
  simp_rw [fderiv_comp_linear_apply H (hH.of_le (by norm_num))] at h
  have hscore : Continuous (fun x => fderiv ℝ H (y,x) (u,0)) := by
    have hh := hH.continuous_fderiv (by norm_num)
    fun_prop
  change _root_.ProbabilityTheory.variance (fun x => fderiv ℝ H (y,A x) (u,0))
    ((volume.restrict (productBalls r)).tilted (fun x => -H (y,A x)))≤C at h
  rw [variance_blockCoordinates_tilted (fun x => H (y,x)) _ hscore.measurable hr.le,
    volume_restrict_closedBall_eq_ball (0 : ι → EuclideanSpace ℝ (Fin 3)) hr.ne'] at h
  exact h


variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

omit [FiniteDimensional ℝ E] in
lemma hessian_comp_linear_apply_on_open (f : D → ℝ) (A : E →L[ℝ] D)
    {s : Set D} (hs : IsOpen s) (hf : ContDiffOn ℝ 2 f s) (x u v : E) (hx : A x∈s) :
    fderiv ℝ (fderiv ℝ (fun y => f (A y))) x u v=
      fderiv ℝ (fderiv ℝ f) (A x) (A u) (A v) := by
  have hp := hs.preimage A.continuous
  have h := A.iteratedFDerivWithin_comp_right hf hs.uniqueDiffOn hp.uniqueDiffOn hx
    (by norm_num : (2:ℕ∞ω)≤2)
  rw [iteratedFDerivWithin_of_isOpen 2 hp hx,iteratedFDerivWithin_of_isOpen 2 hs hx] at h
  have h' := congrArg (fun B => B (fun i : Fin 2 => if i.val=0 then u else v)) h
  simpa only [iteratedFDeriv_two_apply,ContinuousMultilinearMap.compContinuousLinearMap_apply,
    Fin.val_zero,Fin.val_one,ite_true,zero_ne_one,one_ne_zero,ite_false,Function.comp_def] using h'

/-- Variance control on the normalized law of a product of three-dimensional open balls.
The curvature and gradient bounds are required on the larger ball of radius `2*r`. -/
theorem euclideanBlock_variance_le [DecidableEq ι] {r R : ℝ} (hr : 0<r) (hrR : 2*r<R)
    (H F G : (ι → EuclideanSpace ℝ (Fin 3)) → ℝ)
    (hH : ∀x,‖x‖<R→ContDiffAt ℝ 2 H x) (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    {c : ℝ} (hc : 0<c)
    (hcurv : ∀x,‖x‖≤2*r→∀w,
      c*(∑i,‖w i‖^2)≤fderiv ℝ (fderiv ℝ H) x w w)
    (hgrad : ∀x,‖x‖≤2*r→
      (∑i : ι × Fin 3,(fderiv ℝ F x (blockCoordinates (Pi.single i 1)))^2)≤G x) :
    _root_.ProbabilityTheory.variance F
        ((volume.restrict (Metric.ball 0 r)).tilted (fun x => -H x))≤
      (∫ x,G x ∂((volume.restrict (Metric.ball 0 r)).tilted (fun x => -H x)))/c := by
  let A := blockCoordinates (ι := ι) (κ := Fin 3)
  have hnorm (x : ι × Fin 3 → ℝ) (hx : x∈Icc (fun _ => -r) (fun _ => r)) : ‖A x‖≤2*r :=
    (blockCoordinates_norm_le x).trans (mul_le_mul_of_nonneg_left (norm_le_of_mem_symmetric_box hr.le hx) (by norm_num))
  have hH_on : ContDiffOn ℝ 2 H (Metric.ball 0 R) := by
    intro y hy
    exact (hH y (by simpa only [Metric.mem_ball,dist_zero_right] using hy)).contDiffWithinAt
  have hloc (x : ι × Fin 3 → ℝ) (hx : ‖x‖<R/2) :
      ContDiffAt ℝ 2 (fun y => H (A y)) x :=
    (hH (A x) ((blockCoordinates_norm_le x).trans_lt (by linarith))).comp x A.contDiff.contDiffAt
  have h := productBalls_variance_le_of_local hr (show r<R/2 by linarith)
    (fun x => H (A x)) (fun x => F (A x)) (fun x => G (A x)) hloc
    (hF.comp A.contDiff) (hG.comp A.contDiff) hc
    (by
      intro x hx w
      change c*(∑i,(w i)^2)≤fderiv ℝ (fderiv ℝ (fun z => H (A.toContinuousLinearMap z))) x w w
      rw [hessian_comp_linear_apply_on_open H A.toContinuousLinearMap Metric.isOpen_ball hH_on x w w
        (by simpa only [Metric.mem_ball,dist_zero_right,ContinuousLinearEquiv.coe_coe] using (hnorm x hx).trans_lt hrR)]
      simp only [ContinuousLinearEquiv.coe_coe]
      have hh := hcurv (A x) (hnorm x hx) (A w)
      simpa only [A,blockCoordinates_norm_square] using hh)
    (by
      intro x hx
      change (∑i : ι × Fin 3,(fderiv ℝ (fun z => F (A.toContinuousLinearMap z)) x (Pi.single i 1))^2)≤G (A x)
      simp_rw [fderiv_comp_linear_apply F (hF.of_le (by norm_num)) A.toContinuousLinearMap]
      simp only [ContinuousLinearEquiv.coe_coe]
      exact hgrad (A x) (hnorm x hx))
  change _root_.ProbabilityTheory.variance (fun x => F (blockCoordinates x))
      ((volume.restrict (productBalls r)).tilted (fun x => -H (blockCoordinates x)))≤
    (∫x,G (blockCoordinates x) ∂((volume.restrict (productBalls r)).tilted (fun x => -H (blockCoordinates x))))/c at h
  rw [variance_blockCoordinates_tilted H F hF.continuous.measurable hr.le,
    integral_blockCoordinates_tilted H G hr.le,
    volume_restrict_closedBall_eq_ball (0 : ι → EuclideanSpace ℝ (Fin 3)) hr.ne'] at h
  exact h

lemma pi_norm_sq_le_sum_sq {I : Type*} [Fintype I] {V : I → Type*}
    [∀i,NormedAddCommGroup (V i)] (v : ∀i,V i) : ‖v‖^2≤∑i,‖v i‖^2 := by
  have hs : 0≤∑i,‖v i‖^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have h : ‖v‖≤Real.sqrt (∑i,‖v i‖^2) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    apply (Real.le_sqrt (norm_nonneg _) hs).mpr
    exact Finset.single_le_sum (s := Finset.univ) (f := fun j => ‖v j‖^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith [Real.sq_sqrt hs,norm_nonneg v,Real.sqrt_nonneg (∑i,‖v i‖^2)]

/-- The Euclidean coordinate gradient is controlled without a factor for the number of blocks. -/
lemma sum_blockBasis_sq_le_opNorm_sq [DecidableEq ι] [DecidableEq κ]
    (L : (ι → EuclideanSpace ℝ κ) →L[ℝ] ℝ) :
    (∑p : ι × κ,(L (blockCoordinates (Pi.single p 1)))^2)≤‖L‖^2 := by
  let a : ι × κ → ℝ := fun p => L (blockCoordinates (Pi.single p 1))
  let A := blockCoordinates (ι := ι) (κ := κ)
  let q : ℝ := ∑p,(a p)^2
  have hq : 0≤q := Finset.sum_nonneg (fun p _ => sq_nonneg _)
  have hL : L (A a)=q := by
    have h := derivative_eq_sum_coordinates (L.comp A.toContinuousLinearMap) a
    change L (A a)=∑p,a p*L (A (Pi.single p 1)) at h
    simpa only [A,a,q,pow_two] using h
  have hn : ‖A a‖^2≤q := by
    simpa only [A,blockCoordinates_norm_square,q] using pi_norm_sq_le_sum_sq (A a)
  have hbound := L.le_opNorm (A a)
  rw [hL,Real.norm_eq_abs,abs_of_nonneg hq] at hbound
  have hs : q^2≤‖L‖^2*‖A a‖^2 := by
    have hh := (sq_le_sq₀ hq (mul_nonneg (norm_nonneg L) (norm_nonneg (A a)))).mpr hbound
    simpa only [mul_pow] using hh
  have hq2 : q^2≤‖L‖^2*q := hs.trans (mul_le_mul_of_nonneg_left hn (sq_nonneg ‖L‖))
  change q≤‖L‖^2
  nlinarith [sq_nonneg ‖L‖]



/-- Evaluation of a real coordinate in a Euclidean block. -/
def blockCoordinate (i : ι) (j : κ) : (ι → EuclideanSpace ℝ κ) →L[ℝ] ℝ :=
  (PiLp.proj 2 (fun _ : κ => ℝ) j).comp (ContinuousLinearMap.proj i)

omit [Fintype ι] [Fintype κ] in
@[simp] lemma blockCoordinate_apply (i : ι) (j : κ) (A : ι → EuclideanSpace ℝ κ) :
    blockCoordinate i j A=A i j := rfl

lemma norm_blockCoordinate_le (i : ι) (j : κ) : ‖blockCoordinate i j‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro A
  simp only [blockCoordinate_apply,one_mul]
  exact (PiLp.norm_apply_le (A i) j).trans (norm_le_pi_norm A i)

/-- The quadratic source carried by a selected finite set of Euclidean blocks. -/
def blockSquareSource (S : Finset ι) (A : ι → EuclideanSpace ℝ κ) : ℝ :=
  ∑l∈S,‖A l‖^2
omit [Fintype ι] in
lemma blockSquareSource_nonneg (S : Finset ι) (A : ι → EuclideanSpace ℝ κ) :
    0≤blockSquareSource S A := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
lemma contDiff_blockSquareSource (S : Finset ι) : ContDiff ℝ ∞ (blockSquareSource (κ := κ) S) := by
  change ContDiff ℝ ∞ (fun A : ι → EuclideanSpace ℝ κ => ∑l∈S,‖A l‖^2)
  simp only [EuclideanSpace.real_norm_sq_eq]
  fun_prop
lemma hessian_blockSquareSource (S : Finset ι) (A w : ι → EuclideanSpace ℝ κ) :
    fderiv ℝ (fderiv ℝ (blockSquareSource S)) A w w=2*blockSquareSource S w := by
  unfold blockSquareSource
  simp only [EuclideanSpace.real_norm_sq_eq]
  rw [hessian_finset_sum S (fun (l : ι) (A : ι → EuclideanSpace ℝ κ) => ∑j : κ,(A l j)^2) (by intro l;fun_prop)]
  have he (l : ι) :
      fderiv ℝ (fderiv ℝ (fun A : ι → EuclideanSpace ℝ κ => ∑j : κ,(A l j)^2)) A w w=
        2*∑j : κ,(w l j)^2 := by
    change fderiv ℝ (fderiv ℝ (fun A : ι → EuclideanSpace ℝ κ =>
      ∑j : κ,(blockCoordinate l j A)^2)) A w w=_
    rw [hessian_finset_sum Finset.univ (fun j A => (blockCoordinate l j A)^2) (by intro j;fun_prop)]
    simp_rw [hessian_square_linear]
    simp only [blockCoordinate_apply,←pow_two,mul_assoc,←Finset.mul_sum]
  simp_rw [he]
  rw [Finset.mul_sum]

end BlockCoordinates

/-! ## Conditional laws obtained by freezing coordinates -/

section FrozenCoordinates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Insert a tangent vector on a subset, with zero tangent on frozen coordinates. -/
def insertCoordinates (s : Finset ι) : (s → V) →L[ℝ] (ι → V) :=
  ContinuousLinearMap.pi fun i => if h : i∈s then ContinuousLinearMap.proj ⟨i,h⟩ else 0

omit [Fintype ι] in
@[simp] lemma insertCoordinates_apply (s : Finset ι) (A : s → V) (i : ι) :
    insertCoordinates s A i=if h : i∈s then A ⟨i,h⟩ else 0 := by
  simp only [insertCoordinates,pi_apply]
  split_ifs <;> rfl

lemma norm_insertCoordinates_le (s : Finset ι) (A : s → V) :
    ‖insertCoordinates s A‖≤‖A‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg A)).mpr
  intro i
  rw [insertCoordinates_apply]
  split_ifs with hi
  · exact norm_le_pi_norm A ⟨i,hi⟩
  · simpa only [norm_zero] using norm_nonneg A

/-- Preserve the exterior field while replacing exactly the selected coordinates. -/
def freezeCoordinates (s : Finset ι) (b : ι → V) (A : s → V) : ι → V :=
  insertCoordinates s A+fun i => if i∈s then 0 else b i

omit [Fintype ι] in
@[simp] lemma freezeCoordinates_apply (s : Finset ι) (b : ι → V) (A : s → V) (i : ι) :
    freezeCoordinates s b A i=if h : i∈s then A ⟨i,h⟩ else b i := by
  simp only [freezeCoordinates,Pi.add_apply,insertCoordinates_apply]
  split_ifs <;> simp

lemma contDiff_freezeCoordinates (s : Finset ι) (b : ι → V) {k : ℕ∞ω} :
    ContDiff ℝ k (freezeCoordinates s b) := by
  unfold freezeCoordinates
  exact (insertCoordinates (V := V) s).contDiff.add contDiff_const

lemma norm_freezeCoordinates_le (s : Finset ι) (b : ι → V) (A : s → V)
    {r : ℝ} (hr : 0≤r) (hA : ‖A‖≤r) (hb : ∀i∉s,‖b i‖≤r) :
    ‖freezeCoordinates s b A‖≤r := by
  apply (pi_norm_le_iff_of_nonneg hr).mpr
  intro i
  rw [freezeCoordinates_apply]
  split_ifs with hi
  · exact (norm_le_pi_norm A ⟨i,hi⟩).trans hA
  · exact hb i hi

lemma sum_norm_sq_insertCoordinates (s : Finset ι) (A : s → V) :
    (∑i,‖insertCoordinates s A i‖^2)=∑i,‖A i‖^2 := by
  symm
  calc
    _ = ∑i : s,‖insertCoordinates s A i‖^2 := by simp
    _ = ∑i∈s,‖insertCoordinates s A i‖^2 := Finset.sum_coe_sort s (fun i => ‖insertCoordinates s A i‖^2)
    _ = _ := Finset.sum_subset (Finset.subset_univ s) (by
      intro i _ hi
      simp [insertCoordinates_apply,hi])

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

omit [FiniteDimensional ℝ E] in
lemma hessian_comp_affine_apply_on_open (f : D → ℝ) (A : E →L[ℝ] D) (b : D)
    {s : Set D} (hs : IsOpen s) (hf : ContDiffOn ℝ 2 f s) (x u v : E) (hx : A x+b∈s) :
    fderiv ℝ (fderiv ℝ (fun y => f (A y+b))) x u v=
      fderiv ℝ (fderiv ℝ f) (A x+b) (A u) (A v) := by
  have hop : IsOpen ((fun y : D => y+b) ⁻¹' s) := hs.preimage (continuous_id.add continuous_const)
  have hd : ContDiffOn ℝ 2 (fun y : D => f (y+b)) ((fun y : D => y+b) ⁻¹' s) :=
    hf.comp (contDiff_id.add contDiff_const).contDiffOn (fun _ h => h)
  rw [hessian_comp_linear_apply_on_open (fun y : D => f (y+b)) A hop hd x u v hx]
  simpa only [iteratedFDeriv_two_apply,Fin.val_zero,Fin.val_one,ite_true,one_ne_zero,ite_false] using congrArg
    (fun B => B (fun i : Fin 2 => if i.val=0 then A u else A v))
    (iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := f) 2 b (A x))


lemma ball_tilted_probability {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    (H : E → ℝ) {r : ℝ} (hr : 0<r) (hH : ContinuousOn H (Metric.closedBall 0 r)) :
    IsProbabilityMeasure ((volume.restrict (Metric.ball 0 r)).tilted (fun x => -H x)) := by
  have : NeZero (volume.restrict (Metric.ball (0:E) r)) :=
    ⟨fun h => (Metric.measure_ball_pos volume 0 hr).ne' (Measure.restrict_eq_zero.mp h)⟩
  exact isProbabilityMeasure_tilted
    ((hH.neg.rexp.integrableOn_compact (isCompact_closedBall (0:E) r)).mono_set Metric.ball_subset_closedBall)

/-- Freezing arbitrary coordinates preserves the variance constant. Exterior data remain explicit. -/
theorem euclideanBlock_fiber_variance_le_of_exterior_le {r R : ℝ} (hr : 0<r) (hrR : 2*r<R)
    (H : (ι → EuclideanSpace ℝ (Fin 3)) → ℝ)
    (hH : ∀x,‖x‖<R→ContDiffAt ℝ 2 H x)
    {c : ℝ} (hc : 0<c)
    (hcurv : ∀x,‖x‖≤2*r→∀w,
      c*(∑i,‖w i‖^2)≤fderiv ℝ (fderiv ℝ H) x w w)
    (s : Finset ι) (b : ι → EuclideanSpace ℝ (Fin 3)) (hb : ∀i∉s,‖b i‖≤2*r)
    (F G : (s → EuclideanSpace ℝ (Fin 3)) → ℝ) (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    (hgrad : ∀x,‖x‖≤2*r→
      (∑i : s × Fin 3,(fderiv ℝ F x (blockCoordinates (Pi.single i 1)))^2)≤G x) :
    _root_.ProbabilityTheory.variance F
        ((volume.restrict (Metric.ball 0 r)).tilted (fun x => -H (freezeCoordinates s b x)))≤
      (∫x,G x ∂((volume.restrict (Metric.ball 0 r)).tilted (fun x => -H (freezeCoordinates s b x))))/c := by
  have hH_on : ContDiffOn ℝ 2 H (Metric.ball 0 R) := by
    intro x hx
    exact (hH x (by simpa only [Metric.mem_ball,dist_zero_right] using hx)).contDiffWithinAt
  apply euclideanBlock_variance_le hr hrR (fun x => H (freezeCoordinates s b x)) F G
    ?_ hF hG hc ?_ hgrad
  · intro x hx
    have hn : ‖freezeCoordinates s b x‖<R := by
      refine (norm_freezeCoordinates_le s b x (le_max_of_le_left (norm_nonneg x))
        (le_max_left _ _) (fun i hi => (hb i hi).trans (le_max_right _ _))).trans_lt ?_
      exact max_lt hx hrR
    exact (hH _ hn).comp x (contDiff_freezeCoordinates s b).contDiffAt
  · intro x hx w
    have hn : ‖freezeCoordinates s b x‖≤2*r := norm_freezeCoordinates_le s b x (by positivity)
      hx hb
    change c*(∑i,‖w i‖^2)≤fderiv ℝ (fderiv ℝ
      (fun x => H (insertCoordinates s x+(fun i => if i∈s then 0 else b i)))) x w w
    rw [hessian_comp_affine_apply_on_open H (insertCoordinates s) _ Metric.isOpen_ball hH_on x w w
      (by simpa only [Metric.mem_ball,dist_zero_right,freezeCoordinates] using hn.trans_lt hrR)]
    have hh := hcurv _ hn (insertCoordinates s w)
    simpa only [sum_norm_sq_insertCoordinates,freezeCoordinates] using hh

/-- Freezing within the original chart is a special case of the doubled-chart
exterior bound needed for differentiating conditional expectations. -/
theorem euclideanBlock_fiber_variance_le {r R : ℝ} (hr : 0<r) (hrR : 2*r<R)
    (H : (ι → EuclideanSpace ℝ (Fin 3)) → ℝ)
    (hH : ∀x,‖x‖<R→ContDiffAt ℝ 2 H x)
    {c : ℝ} (hc : 0<c)
    (hcurv : ∀x,‖x‖≤2*r→∀w,
      c*(∑i,‖w i‖^2)≤fderiv ℝ (fderiv ℝ H) x w w)
    (s : Finset ι) (b : ι → EuclideanSpace ℝ (Fin 3)) (hb : ∀i∉s,‖b i‖≤r)
    (F G : (s → EuclideanSpace ℝ (Fin 3)) → ℝ) (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    (hgrad : ∀x,‖x‖≤2*r→
      (∑i : s × Fin 3,(fderiv ℝ F x (blockCoordinates (Pi.single i 1)))^2)≤G x) :
    _root_.ProbabilityTheory.variance F
        ((volume.restrict (Metric.ball 0 r)).tilted (fun x => -H (freezeCoordinates s b x)))≤
      (∫x,G x ∂((volume.restrict (Metric.ball 0 r)).tilted (fun x => -H (freezeCoordinates s b x))))/c :=
  euclideanBlock_fiber_variance_le_of_exterior_le hr hrR H hH hc hcurv s b
    (fun i hi => (hb i hi).trans (by linarith)) F G hF hG hgrad


/-- Uniform directional score variance after freezing arbitrary coordinates.
The potential is required to be smooth only near the actual integration chart. -/
theorem euclideanBlock_fiber_score_variance_le {r R : ℝ} (hr : 0<r) (hrR : 2*r<R)
    (H : (ι → EuclideanSpace ℝ (Fin 3)) → ℝ)
    (hH : ∀x,‖x‖<R→ContDiffAt ℝ 2 H x)
    {c C : ℝ} (hc : 0<c)
    (hcurv : ∀x,‖x‖≤2*r→∀w,
      c*(∑i,‖w i‖^2)≤fderiv ℝ (fderiv ℝ H) x w w)
    (hupper : ∀x,‖x‖≤2*r→∀w,
      fderiv ℝ (fderiv ℝ H) x w w≤C*(∑i,‖w i‖^2))
    (s : Finset ι) (b : ι → EuclideanSpace ℝ (Fin 3)) (hb : ∀i∉s,‖b i‖≤2*r)
    (w : ι → EuclideanSpace ℝ (Fin 3)) :
    _root_.ProbabilityTheory.variance (fun x => fderiv ℝ H (freezeCoordinates s b x) w)
        ((volume.restrict (Metric.ball 0 r)).tilted (fun x => -H (freezeCoordinates s b x)))≤
      C*(∑i,‖w i‖^2) := by
  obtain ⟨J,hJ,hJeq⟩ := exists_contDiff_extension_ball H
    (r := (2*r+R)/2) (R := R) (by linarith) (by linarith) hH
  have heq (x : ι → EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖≤2*r) : J=ᶠ[𝓝 x] H :=
    hJeq x (hx.trans_lt (by linarith))
  let b₀ : ι → EuclideanSpace ℝ (Fin 3) := fun i => if i∈s then 0 else b i
  let P : ℝ × (s → EuclideanSpace ℝ (Fin 3)) →L[ℝ] (ι → EuclideanSpace ℝ (Fin 3)) :=
    (fst ℝ ℝ _).smulRight w+(insertCoordinates s).comp (snd ℝ ℝ _)
  let K : ℝ × (s → EuclideanSpace ℝ (Fin 3)) → ℝ := fun p => J (P p+b₀)
  have hK : ContDiff ℝ 2 K := hJ.comp (P.contDiff.add contDiff_const)
  have hp (x : s → EuclideanSpace ℝ (Fin 3)) : P (0,x)+b₀=freezeCoordinates s b x := by
    simp [P,b₀,freezeCoordinates]
  have hpu : P (1,0)=w := by simp [P]
  have hpi (v : s → EuclideanSpace ℝ (Fin 3)) : P (0,v)=insertCoordinates s v := by simp [P]
  have hn (x : s → EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖≤2*r) :
      ‖freezeCoordinates s b x‖≤2*r := norm_freezeCoordinates_le s b x (by positivity) hx hb
  have hh (x : s → EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖≤2*r)
      (v z : ℝ × (s → EuclideanSpace ℝ (Fin 3))) :
      fderiv ℝ (fderiv ℝ K) (0,x) v z=
        fderiv ℝ (fderiv ℝ H) (freezeCoordinates s b x) (P v) (P z) := by
    change fderiv ℝ (fderiv ℝ (fun p => J (P p+b₀))) (0,x) v z=_
    rw [hessian_comp_affine_apply_on_open J P b₀ isOpen_univ hJ.contDiffOn _ _ _ (mem_univ _),hp,
      (heq _ (hn x hx)).fderiv.fderiv_eq]
  have h := euclideanBlock_score_variance_le hr K hK (0:ℝ) hc
    (by
      intro x hx v
      rw [hh x hx]
      exact (mul_nonneg hc.le (Finset.sum_nonneg (fun i _ => sq_nonneg _))).trans
        (hcurv _ (hn x hx) (P v)))
    (by
      intro x hx v
      rw [hh x hx,hpi]
      have h := hcurv _ (hn x hx) (insertCoordinates s v)
      simpa only [sum_norm_sq_insertCoordinates] using h)
    (1:ℝ) (C := C*(∑i,‖w i‖^2)) (by
      intro x hx
      have hx' : ‖x‖≤2*r := hx.trans (by linarith)
      rw [hh x hx',hpu]
      exact hupper _ (hn x hx') w)
  have hd (x : s → EuclideanSpace ℝ (Fin 3)) :
      fderiv ℝ K (0,x) (1,0)=fderiv ℝ J (freezeCoordinates s b x) w := by
    have h := ((hJ.differentiable (by norm_num) (P (0,x)+b₀)).hasFDerivAt.comp (0,x)
      (P.hasFDerivAt.add_const b₀)).fderiv
    change fderiv ℝ K (0,x)=_ at h
    rw [h]
    simp only [coe_comp,Function.comp_apply,hp,hpu]
  have hμ : (volume.restrict (Metric.ball (0 : s → EuclideanSpace ℝ (Fin 3)) r)).tilted
      (fun x => -K (0,x))=
      (volume.restrict (Metric.ball 0 r)).tilted (fun x => -H (freezeCoordinates s b x)) := by
    apply tilted_congr
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hx' : ‖x‖≤2*r := by
      have hx'' : ‖x‖<r := by simpa only [Metric.mem_ball,dist_zero_right] using hx
      linarith
    dsimp only [K]
    rw [hp,(heq _ (hn x hx')).self_of_nhds]
  simp_rw [hd] at h
  rw [hμ] at h
  have he : (fun x => fderiv ℝ J (freezeCoordinates s b x) w)=ᵐ[
      (volume.restrict (Metric.ball 0 r)).tilted (fun x => -H (freezeCoordinates s b x))]
      fun x => fderiv ℝ H (freezeCoordinates s b x) w := by
    filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem measurableSet_ball)] with x hx
    have hx' : ‖x‖≤2*r := by
      have hx'' : ‖x‖<r := by simpa only [Metric.mem_ball,dist_zero_right] using hx
      linarith
    rw [(heq _ (hn x hx')).fderiv_eq]
  rwa [_root_.ProbabilityTheory.variance_congr he] at h


end FrozenCoordinates

end FiniteDimensionalCalculus

/-! ## Compact charts and exact conditional splitting -/

section ClosedBallIntegration
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- Reference volume on the compact chart, prior to normalization. -/
def closedBallVolume (r : ℝ) : Measure (Metric.closedBall (0 : E) r) :=
  Measure.comap Subtype.val volume

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
lemma closedBallVolume_univ (r : ℝ) : closedBallVolume (E := E) r univ=volume (Metric.closedBall (0 : E) r) := by
  rw [closedBallVolume,comap_subtype_coe_apply measurableSet_closedBall]
  simp only [image_univ,Subtype.range_coe]

instance closedBallVolume_finite (r : ℝ) : IsFiniteMeasure (closedBallVolume (E := E) r) where
  measure_univ_lt_top := by
    rw [closedBallVolume_univ]
    exact (isCompact_closedBall (0 : E) r).measure_lt_top

/-- The normalized volume measure on the same compact chart. -/
def closedBallProbability (r : ℝ) : Measure (Metric.closedBall (0 : E) r) :=
  (closedBallVolume r).tilted (fun _ => 0)

lemma closedBallProbability_probability {r : ℝ} (hr : 0<r) :
    IsProbabilityMeasure (closedBallProbability (E := E) r) := by
  have : NeZero (closedBallVolume (E := E) r) := ⟨by
    intro h
    have hz := congrArg (fun μ : Measure (Metric.closedBall (0 : E) r) => μ univ) h
    rw [closedBallVolume_univ] at hz
    simp only [Measure.coe_zero,Pi.zero_apply] at hz
    exact (Metric.measure_closedBall_pos volume 0 hr).ne' hz⟩
  exact isProbabilityMeasure_tilted (by simp)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
lemma integral_closedBallProbability (r : ℝ) (F : E → ℝ) :
    (∫ x : Metric.closedBall (0 : E) r,F x ∂closedBallProbability r)=
      (∫ x in Metric.closedBall (0 : E) r,F x)/(volume.real (Metric.closedBall (0 : E) r)) := by
  rw [closedBallProbability,tilted_const',integral_smul_measure]
  rw [closedBallVolume_univ]
  simp only [ENNReal.toReal_inv,smul_eq_mul,closedBallVolume,integral_subtype_comap measurableSet_closedBall,
    measureReal_def,div_eq_mul_inv,mul_comm]

lemma integral_closedBallProbability_tilted {r : ℝ} (hr : 0<r) (H F : E → ℝ) :
    (∫x : Metric.closedBall (0 : E) r,F x ∂((closedBallProbability r).tilted (fun x => -H x)))=
      ∫x,F x ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun x => -H x)) := by
  rw [integral_tilted_neg,integral_tilted_neg]
  rw [integral_closedBallProbability r (fun x : E => F x*Real.exp (-H x)),
    integral_closedBallProbability r (fun x : E => Real.exp (-H x))]
  have hv : volume.real (Metric.closedBall (0 : E) r)≠0 :=
    (ENNReal.toReal_pos (Metric.measure_closedBall_pos volume 0 hr).ne'
      ((isCompact_closedBall (0 : E) r).measure_lt_top.ne)).ne'
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  rw [mul_assoc,←mul_assoc (volume.real (Metric.closedBall (0 : E) r))⁻¹,
    inv_mul_cancel₀ hv,one_mul]

end ClosedBallIntegration


export Mettapedia.ProbabilityTheory.ConditionalMoments (tilted_add_const tilted_neg_eq_of_sub_eq)

lemma measurePreserving_normalize {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    {f : S → T} {μ : Measure S} {ν : Measure T} (hf : MeasurePreserving f μ ν) :
    MeasurePreserving f (μ.tilted (fun _ => 0)) (ν.tilted (fun _ => 0)) := by
  have hm : μ univ=ν univ := by simpa using hf.measure_preimage MeasurableSet.univ.nullMeasurableSet
  simpa only [tilted_const',hm] using hf.smul_measure (μ univ)⁻¹

lemma normalized_prod {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (μ : Measure S) (ν : Measure T) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (μ.tilted (fun _ => 0)).prod (ν.tilted (fun _ => 0))=(μ.prod ν).tilted (fun _ => 0) := by
  simp only [tilted_const',Measure.prod_smul_left,Measure.prod_smul_right,smul_smul]
  congr 1
  rw [←univ_prod_univ,Measure.prod_prod,ENNReal.mul_inv]
  · exact mul_comm _ _
  · exact Or.inr (measure_ne_top ν _)
  · exact Or.inl (measure_ne_top μ _)

section SplitClosedBall
variable {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasureSpace V] [BorelSpace V] [Measure.IsAddHaarMeasure (volume : Measure V)]

omit [BorelSpace V] in
lemma measurePreserving_split_closedBall (s : Finset ι) {r : ℝ} (hr : 0≤r) :
    MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => V) (fun i => i∈s))
      (volume.restrict (Metric.closedBall (0 : ι → V) r))
      ((volume.restrict (Metric.closedBall (0 : s → V) r)).prod
        (volume.restrict (Metric.closedBall (0 : {i // i∉s} → V) r))) := by
  let subBall (fs : Fintype s) : Measure (s → V) :=
    letI := fs
    volume.restrict (Metric.closedBall (0 : s → V) r)
  change MeasurePreserving _ _ ((subBall inferInstance).prod _)
  rw [show (inferInstance : Fintype s) = Subtype.fintype (fun i => i∈s) from Subsingleton.elim _ _]
  letI : Fintype s := Subtype.fintype (fun i => i∈s)
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => V) (fun i => i∈s)
  have hpre : e ⁻¹' (Metric.closedBall (0 : s → V) r ×ˢ Metric.closedBall (0 : {i // i∉s} → V) r)=
      Metric.closedBall (0 : ι → V) r := by
    ext A
    simp only [mem_preimage,mem_prod,Metric.mem_closedBall,dist_zero_right]
    change (‖(fun i : s => A i)‖≤r ∧ ‖(fun i : {i // i∉s} => A i)‖≤r) ↔ ‖A‖≤r
    rw [pi_norm_le_iff_of_nonneg hr,pi_norm_le_iff_of_nonneg hr,pi_norm_le_iff_of_nonneg hr]
    constructor
    · rintro ⟨h₁,h₂⟩ i
      by_cases hi : i∈s
      · exact h₁ ⟨i,hi⟩
      · exact h₂ ⟨i,hi⟩
    · intro h
      exact ⟨fun i => h i,fun i => h i⟩
  have h := (volume_preserving_piEquivPiSubtypeProd (fun _ : ι => V) (fun i => i∈s)).restrict_preimage_emb
    e.measurableEmbedding (Metric.closedBall (0 : s → V) r ×ˢ Metric.closedBall (0 : {i // i∉s} → V) r)
  rw [hpre] at h
  simp only [Measure.volume_eq_prod,←Measure.prod_restrict] at h
  exact h

end SplitClosedBall

section CompactInclusion
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
lemma measurePreserving_closedBallProbability (r : ℝ) :
    MeasurePreserving (Subtype.val : Metric.closedBall (0 : E) r → E)
      (closedBallProbability r) ((volume.restrict (Metric.closedBall 0 r)).tilted (fun _ => 0)) := by
  have h : MeasurePreserving (Subtype.val : Metric.closedBall (0 : E) r → E)
      (closedBallVolume r) (volume.restrict (Metric.closedBall 0 r)) :=
    ⟨measurable_subtype_coe,map_comap_subtype_coe measurableSet_closedBall volume⟩
  exact measurePreserving_normalize h

lemma measurePreserving_closedBallProbability_tilted (r : ℝ) (H : E → ℝ) :
    MeasurePreserving (Subtype.val : Metric.closedBall (0 : E) r → E)
      ((closedBallProbability r).tilted (fun x => -H x))
      ((volume.restrict (Metric.closedBall 0 r)).tilted (fun x => -H x)) := by
  have h := measurePreserving_tilted_embedding (measurePreserving_closedBallProbability (E := E) r)
    (MeasurableEmbedding.subtype_coe measurableSet_closedBall) H
  have hi : Integrable (fun _ : E => Real.exp 0) (volume.restrict (Metric.closedBall 0 r)) :=
    continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) r)
  rw [tilted_tilted hi,show ((fun _ : E => (0:ℝ))+(fun x => -H x))=(fun x => -H x) by ext x;simp] at h
  exact h

end CompactInclusion


section JoinClosedBalls
variable {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasureSpace V] [BorelSpace V] [Measure.IsAddHaarMeasure (volume : Measure V)]

/-- Assemble an exterior chart and an interior chart on complementary coordinates. -/
def closedBallSplitJoin (s : Finset ι) (r : ℝ)
    (p : Metric.closedBall (0 : {i // i∉s} → V) r × Metric.closedBall (0 : s → V) r) : ι → V :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => V) (fun i => i∈s)).symm (p.2.val,p.1.val)

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V]
  [Measure.IsAddHaarMeasure (volume : Measure V)] in
@[simp] lemma closedBallSplitJoin_apply (s : Finset ι) (r : ℝ)
    (p : Metric.closedBall (0 : {i // i∉s} → V) r × Metric.closedBall (0 : s → V) r) (i : ι) :
    closedBallSplitJoin s r p i=if h : i∈s then p.2.val ⟨i,h⟩ else p.1.val ⟨i,h⟩ := rfl

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V]
  [Measure.IsAddHaarMeasure (volume : Measure V)] in
lemma continuous_closedBallSplitJoin (s : Finset ι) (r : ℝ) :
    Continuous (closedBallSplitJoin (V := V) s r) :=
  (Homeomorph.piEquivPiSubtypeProd (fun i => i∈s) (fun _ : ι => V)).symm.continuous.comp
    ((continuous_subtype_val.comp continuous_snd).prodMk (continuous_subtype_val.comp continuous_fst))

omit [Measure.IsAddHaarMeasure (volume : Measure V)] in
lemma measurableEmbedding_closedBallSplitJoin (s : Finset ι) (r : ℝ) :
    MeasurableEmbedding (closedBallSplitJoin (V := V) s r) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => V) (fun i => i∈s)).symm.measurableEmbedding.comp
    (MeasurableEquiv.prodComm.measurableEmbedding.comp
      ((MeasurableEmbedding.subtype_coe measurableSet_closedBall).prodMap
        (MeasurableEmbedding.subtype_coe measurableSet_closedBall)))

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V]
  [Measure.IsAddHaarMeasure (volume : Measure V)] in
lemma norm_closedBallSplitJoin_le (s : Finset ι) {r : ℝ} (hr : 0≤r)
    (p : Metric.closedBall (0 : {i // i∉s} → V) r × Metric.closedBall (0 : s → V) r) :
    ‖closedBallSplitJoin s r p‖≤r := by
  apply (pi_norm_le_iff_of_nonneg hr).mpr
  intro i
  rw [closedBallSplitJoin_apply]
  split_ifs with hi
  · exact (norm_le_pi_norm p.2.val ⟨i,hi⟩).trans (by simpa only [Metric.mem_closedBall,dist_zero_right] using p.2.property)
  · exact (norm_le_pi_norm p.1.val ⟨i,hi⟩).trans (by simpa only [Metric.mem_closedBall,dist_zero_right] using p.1.property)

lemma measurePreserving_closedBallSplitJoin (s : Finset ι) {r : ℝ} (hr : 0<r) :
    MeasurePreserving (closedBallSplitJoin (V := V) s r)
      ((closedBallProbability (E := {i // i∉s} → V) r).prod (closedBallProbability (E := s → V) r))
      ((volume.restrict (Metric.closedBall (0 : ι → V) r)).tilted (fun _ => 0)) := by
  have hprobIn : IsProbabilityMeasure (closedBallProbability (E := s → V) r) :=
    closedBallProbability_probability (E := s → V) hr
  have hprobOut : IsProbabilityMeasure (closedBallProbability (E := {i // i∉s} → V) r) :=
    closedBallProbability_probability (E := {i // i∉s} → V) hr
  have : SigmaFinite (closedBallProbability (E := s → V) r) := IsFiniteMeasure.toSigmaFinite _
  have : SigmaFinite (closedBallProbability (E := {i // i∉s} → V) r) := IsFiniteMeasure.toSigmaFinite _
  have : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : s → V) r)) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall (0 : s → V) r).measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : {i // i∉s} → V) r)) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall (0 : {i // i∉s} → V) r).measure_lt_top.ne
  have hs := measurePreserving_normalize (MeasurePreserving.symm
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => V) (fun i => i∈s))
    (measurePreserving_split_closedBall s hr.le))
  rw [←normalized_prod] at hs
  exact hs.comp (Measure.measurePreserving_swap.comp
    ((measurePreserving_closedBallProbability (E := {i // i∉s} → V) r).prod
      (measurePreserving_closedBallProbability (E := s → V) r)))

lemma measurePreserving_closedBallSplitJoin_tilted (s : Finset ι) {r : ℝ} (hr : 0<r)
    (H : (ι → V) → ℝ) :
    MeasurePreserving (closedBallSplitJoin (V := V) s r)
      (((closedBallProbability (E := {i // i∉s} → V) r).prod (closedBallProbability (E := s → V) r)).tilted
        (fun x => -H (closedBallSplitJoin s r x)))
      ((volume.restrict (Metric.closedBall (0 : ι → V) r)).tilted (fun x => -H x)) := by
  have h := measurePreserving_tilted_embedding (measurePreserving_closedBallSplitJoin (V := V) s hr)
    (measurableEmbedding_closedBallSplitJoin s r) H
  have hi : Integrable (fun _ : ι → V => Real.exp 0) (volume.restrict (Metric.closedBall 0 r)) :=
    continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ι → V) r)
  rw [tilted_tilted hi,show ((fun _ : ι → V => (0:ℝ))+(fun x => -H x))=(fun x => -H x) by ext x;simp] at h
  exact h

end JoinClosedBalls

/-! ## Fluctuations of exact conditional means -/

section BallParameter
variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  [MeasureSpace T] [BorelSpace T] [Measure.IsAddHaarMeasure (volume : Measure T)]

lemma closedBall_partition_pos (H : T → ℝ) (hH : Continuous H) {r : ℝ} (hr : 0<r) :
    0<∫x in Metric.closedBall (0 : T) r,Real.exp (-H x) := by
  have : NeZero (volume.restrict (Metric.closedBall (0:T) r)) :=
    ⟨fun h => (Metric.measure_closedBall_pos volume 0 hr).ne' (Measure.restrict_eq_zero.mp h)⟩
  exact integral_exp_pos (hH.neg.rexp.continuousOn.integrableOn_compact (isCompact_closedBall (0:T) r))

lemma contDiff_two_integral_tilted_ball (H f : E × T → ℝ)
    (hH : ContDiff ℝ 2 H) (hf : ContDiff ℝ 2 f) {r : ℝ} (hr : 0<r) :
    ContDiff ℝ 2 (fun y => ∫x,f (y,x) ∂((volume.restrict (Metric.ball 0 r)).tilted (fun x => -H (y,x)))) := by
  rw [←volume_restrict_closedBall_eq_ball (0:T) hr.ne']
  exact contDiff_two_integral_tilted_compact H f hH hf (isCompact_closedBall _ _)
    (fun y => closedBall_partition_pos _ (by fun_prop) hr)

lemma contDiff_two_variance_tilted_ball (H : E × T → ℝ) (f : T → ℝ)
    (hH : ContDiff ℝ 2 H) (hf : ContDiff ℝ 2 f) {r : ℝ} (hr : 0<r) :
    ContDiff ℝ 2 (fun y => _root_.ProbabilityTheory.variance f
      ((volume.restrict (Metric.ball 0 r)).tilted (fun x => -H (y,x)))) := by
  rw [←volume_restrict_closedBall_eq_ball (0:T) hr.ne']
  exact contDiff_two_variance_tilted_compact H f hH hf (isCompact_closedBall _ _)
    (fun y => closedBall_partition_pos _ (by fun_prop) hr)

end BallParameter

section ConditionalMeanBounds
open ContinuousLinearMap
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma sum_blockBasis_sq_le_of_apply_sq_le (L : (ι → EuclideanSpace ℝ κ) →L[ℝ] ℝ)
    {C : ℝ} (hC : 0≤C) (hL : ∀w,(L w)^2≤C*(∑i,‖w i‖^2)) :
    (∑p : ι × κ,(L (blockCoordinates (Pi.single p 1)))^2)≤C := by
  let a : ι × κ → ℝ := fun p => L (blockCoordinates (Pi.single p 1))
  let A := blockCoordinates (ι := ι) (κ := κ)
  let q : ℝ := ∑p,(a p)^2
  have hq : 0≤q := Finset.sum_nonneg (fun p _ => sq_nonneg _)
  have he : L (A a)=q := by
    have h := derivative_eq_sum_coordinates (L.comp A.toContinuousLinearMap) a
    change L (A a)=∑p,a p*L (A (Pi.single p 1)) at h
    simpa only [A,a,q,pow_two] using h
  have h := hL (A a)
  rw [he] at h
  simp only [A,blockCoordinates_norm_square] at h
  change q≤C
  change q^2≤C*q at h
  nlinarith

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Freeze and replace are jointly linear in the exterior and interior fields. -/
def freezeCoordinatesLinear (s : Finset ι) : ((ι → V) × (s → V)) →L[ℝ] (ι → V) :=
  (insertCoordinates s).comp (snd ℝ (ι → V) (s → V))+
    ContinuousLinearMap.pi (fun i => if i∈s then 0 else
      (proj i : (ι → V) →L[ℝ] V).comp (fst ℝ (ι → V) (s → V)))

omit [Fintype ι] in
@[simp] lemma freezeCoordinatesLinear_apply (s : Finset ι) (b : ι → V) (x : s → V) :
    freezeCoordinatesLinear s (b,x)=freezeCoordinates s b x := by
  ext i
  by_cases hi : i∈s <;> simp [freezeCoordinatesLinear,freezeCoordinates_apply,hi]

lemma sum_norm_sq_freeze_zero_le (s : Finset ι) (b : ι → V) :
    (∑i,‖freezeCoordinates s b 0 i‖^2)≤∑i,‖b i‖^2 := by
  apply Finset.sum_le_sum
  intro i _
  rw [freezeCoordinates_apply]
  split_ifs <;> simp

/-- The squared Euclidean gradient of a conditional mean is bounded by the
conditional variance times the ambient upper curvature constant. -/
theorem euclideanBlock_fiberMean_gradient_le {r : ℝ} (hr : 0<r)
    (H : (ι → EuclideanSpace ℝ (Fin 3)) → ℝ) (hH : ContDiff ℝ 2 H)
    {c C : ℝ} (hc : 0<c) (hC : 0≤C)
    (hcurv : ∀x,‖x‖≤2*r→∀w,
      c*(∑i,‖w i‖^2)≤fderiv ℝ (fderiv ℝ H) x w w)
    (hupper : ∀x,‖x‖≤2*r→∀w,
      fderiv ℝ (fderiv ℝ H) x w w≤C*(∑i,‖w i‖^2))
    (s : Finset ι) (f : (s → EuclideanSpace ℝ (Fin 3)) → ℝ) (hf : ContDiff ℝ 2 f)
    (b : ι → EuclideanSpace ℝ (Fin 3)) (hb : ‖b‖≤2*r) :
    (∑i : ι × Fin 3,(fderiv ℝ
      (fun z => ∫x,f x ∂((volume.restrict (Metric.ball 0 r)).tilted
        (fun x => -H (freezeCoordinates s z x)))) b (blockCoordinates (Pi.single i 1)))^2)≤
      C*_root_.ProbabilityTheory.variance f
        ((volume.restrict (Metric.ball 0 r)).tilted (fun x => -H (freezeCoordinates s b x))) := by
  let A := blockCoordinates (ι := s) (κ := Fin 3)
  let P : (ι → EuclideanSpace ℝ (Fin 3)) × (s × Fin 3 → ℝ) →L[ℝ]
      (ι → EuclideanSpace ℝ (Fin 3)) :=
    (freezeCoordinatesLinear s).comp
      ((fst ℝ _ _).prod (A.toContinuousLinearMap.comp (snd ℝ _ _)))
  have hp (z : ι → EuclideanSpace ℝ (Fin 3)) (x : s × Fin 3 → ℝ) :
      P (z,x)=freezeCoordinates s z (A x) := by
    change freezeCoordinatesLinear s (z,A x)=_
    exact freezeCoordinatesLinear_apply _ _ _
  have hn (x : s × Fin 3 → ℝ) (hx : x∈Icc (fun _ => -r) (fun _ => r)) :
      ‖P (b,x)‖≤2*r := by
    rw [hp]
    apply norm_freezeCoordinates_le _ _ _ (by positivity)
    · exact (blockCoordinates_norm_le x).trans
        (mul_le_mul_of_nonneg_left (norm_le_of_mem_symmetric_box hr.le hx) (by norm_num))
    · intro i _
      exact (norm_le_pi_norm b i).trans hb
  have he : (fun z => ∫x,f (A x) ∂((volume.restrict (productBalls r)).tilted (fun x => -H (P (z,x)))))=
      (fun z => ∫x,f x ∂((volume.restrict (Metric.ball 0 r)).tilted (fun x => -H (freezeCoordinates s z x)))) := by
    funext z
    simp_rw [hp]
    change (∫x,f (blockCoordinates x) ∂((volume.restrict (productBalls r)).tilted
      (fun x => -H (freezeCoordinates s z (blockCoordinates x)))))=_
    rw [integral_blockCoordinates_tilted (fun x => H (freezeCoordinates s z x)) f hr.le,
      volume_restrict_closedBall_eq_ball (0 : s → EuclideanSpace ℝ (Fin 3)) hr.ne']
  apply sum_blockBasis_sq_le_of_apply_sq_le _
    (mul_nonneg hC (_root_.ProbabilityTheory.variance_nonneg _ _))
  intro w
  have h := fderiv_integral_tilted_productBalls_sq_le hr (fun p => H (P p)) (fun x => f (A x))
    (hH.comp P.contDiff) (hf.comp A.contDiff) b hc
    (by
      intro x hx v
      rw [hessian_comp_linear_apply H hH]
      exact (mul_nonneg hc.le (Finset.sum_nonneg (fun i _ => sq_nonneg _))).trans
        (hcurv _ (hn x hx) (P v)))
    (by
      intro x hx v
      rw [hessian_comp_linear_apply H hH]
      have hv : P (0,v)=insertCoordinates s (A v) := by
        rw [hp]
        ext i
        simp [freezeCoordinates_apply,insertCoordinates_apply]
      rw [hv]
      have h := hcurv _ (hn x hx) (insertCoordinates s (A v))
      simpa only [sum_norm_sq_insertCoordinates,A,blockCoordinates_norm_square] using h) w
    (C := C*(∑i,‖w i‖^2)) (by
      intro x hx
      rw [hessian_comp_linear_apply H hH]
      refine (hupper _ (hn x (productBalls_subset_box hr.le hx)) (P (w,0))).trans ?_
      apply mul_le_mul_of_nonneg_left _ hC
      rw [hp,map_zero]
      exact sum_norm_sq_freeze_zero_le s w)
  change (fderiv ℝ (fun z => ∫x,f (A x) ∂((volume.restrict (productBalls r)).tilted
    (fun x => -H (P (z,x))))) b w)^2≤_ at h
  rw [he] at h
  simp_rw [hp] at h
  rw [variance_blockCoordinates_tilted (fun x => H (freezeCoordinates s b x)) f hf.continuous.measurable hr.le,
    volume_restrict_closedBall_eq_ball (0 : s → EuclideanSpace ℝ (Fin 3)) hr.ne'] at h
  convert h using 1
  ring

theorem euclideanBlock_variance_fiberMean_le {r : ℝ} (hr : 0<r)
    (H : (ι → EuclideanSpace ℝ (Fin 3)) → ℝ) (hH : ContDiff ℝ 2 H)
    {c C : ℝ} (hc : 0<c) (hC : 0≤C)
    (hcurv : ∀x,‖x‖≤2*r→∀w,
      c*(∑i,‖w i‖^2)≤fderiv ℝ (fderiv ℝ H) x w w)
    (hupper : ∀x,‖x‖≤2*r→∀w,
      fderiv ℝ (fderiv ℝ H) x w w≤C*(∑i,‖w i‖^2))
    (s : Finset ι) (f : (s → EuclideanSpace ℝ (Fin 3)) → ℝ) (hf : ContDiff ℝ 2 f) :
    _root_.ProbabilityTheory.variance
        (fun z => ∫x,f x ∂((volume.restrict (Metric.ball 0 r)).tilted
          (fun x => -H (freezeCoordinates s z x))))
        ((volume.restrict (Metric.ball 0 r)).tilted (fun x => -H x))≤
      (C/c)*(∫z,_root_.ProbabilityTheory.variance f
        ((volume.restrict (Metric.ball 0 r)).tilted (fun x => -H (freezeCoordinates s z x)))
        ∂((volume.restrict (Metric.ball 0 r)).tilted (fun x => -H x))) := by
  have hJ : ContDiff ℝ 2 (fun p : (ι → EuclideanSpace ℝ (Fin 3)) × (s → EuclideanSpace ℝ (Fin 3)) =>
      H (freezeCoordinates s p.1 p.2)) := by
    simpa only [Function.comp_def,←freezeCoordinatesLinear_apply] using
      hH.comp (freezeCoordinatesLinear s).contDiff
  have hmean := contDiff_two_integral_tilted_ball _ (fun p => f p.2) hJ (hf.comp contDiff_snd) hr
  have hvar := contDiff_two_variance_tilted_ball _ f hJ hf hr
  have h := euclideanBlock_variance_le hr (R := 2*r+1) (by linarith) H _ _
    (fun _ _ => hH.contDiffAt) hmean (contDiff_const.mul hvar) hc hcurv
    (fun b hb => euclideanBlock_fiberMean_gradient_le hr H hH hc hC hcurv hupper s f hf b hb)
  rw [integral_const_mul] at h
  convert h using 1
  ring

/-- A local potential suffices to bound the variance of its actual conditional
mean. The normalizers and the outer generated probability law are unchanged. -/
theorem euclideanBlock_variance_fiberMean_le_of_local {r R : ℝ} (hr : 0<r) (hrR : 2*r<R)
    (H : (ι → EuclideanSpace ℝ (Fin 3)) → ℝ)
    (hH : ∀x,‖x‖<R→ContDiffAt ℝ 2 H x)
    {c C : ℝ} (hc : 0<c) (hC : 0≤C)
    (hcurv : ∀x,‖x‖≤2*r→∀w,
      c*(∑i,‖w i‖^2)≤fderiv ℝ (fderiv ℝ H) x w w)
    (hupper : ∀x,‖x‖≤2*r→∀w,
      fderiv ℝ (fderiv ℝ H) x w w≤C*(∑i,‖w i‖^2))
    (s : Finset ι) (f : (s → EuclideanSpace ℝ (Fin 3)) → ℝ) (hf : ContDiff ℝ 2 f) :
    _root_.ProbabilityTheory.variance
        (fun z => ∫x,f x ∂((volume.restrict (Metric.ball 0 r)).tilted
          (fun x => -H (freezeCoordinates s z x))))
        ((volume.restrict (Metric.ball 0 r)).tilted (fun x => -H x))≤
      (C/c)*(∫z,_root_.ProbabilityTheory.variance f
        ((volume.restrict (Metric.ball 0 r)).tilted (fun x => -H (freezeCoordinates s z x)))
        ∂((volume.restrict (Metric.ball 0 r)).tilted (fun x => -H x))) := by
  obtain ⟨J,hJ,hJeq⟩ := exists_contDiff_extension_ball H
    (r := (2*r+R)/2) (R := R) (by linarith) (by linarith) hH
  have heq (x : ι → EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖≤2*r) : J=ᶠ[𝓝 x] H :=
    hJeq x (hx.trans_lt (by linarith))
  let μ (K : (ι → EuclideanSpace ℝ (Fin 3)) → ℝ) :=
    (volume.restrict (Metric.ball (0 : ι → EuclideanSpace ℝ (Fin 3)) r)).tilted (fun x => -K x)
  let ν (K : (ι → EuclideanSpace ℝ (Fin 3)) → ℝ) (b : ι → EuclideanSpace ℝ (Fin 3)) :=
    (volume.restrict (Metric.ball (0 : s → EuclideanSpace ℝ (Fin 3)) r)).tilted
      (fun x => -K (freezeCoordinates s b x))
  have hμ : μ J=μ H := by
    apply tilted_congr
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hx' : ‖x‖<r := by simpa only [Metric.mem_ball,dist_zero_right] using hx
    rw [(heq x (by linarith)).self_of_nhds]
  have hν (b : ι → EuclideanSpace ℝ (Fin 3)) (hb : ‖b‖≤2*r) : ν J b=ν H b := by
    apply tilted_congr
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hx' : ‖x‖<r := by simpa only [Metric.mem_ball,dist_zero_right] using hx
    have hn : ‖freezeCoordinates s b x‖≤2*r := norm_freezeCoordinates_le s b x
      (by positivity) (by linarith) (fun i _ => (norm_le_pi_norm b i).trans hb)
    rw [(heq _ hn).self_of_nhds]
  have h := euclideanBlock_variance_fiberMean_le hr J hJ hc hC
    (by intro x hx w;rw [(heq x hx).fderiv.fderiv_eq];exact hcurv x hx w)
    (by intro x hx w;rw [(heq x hx).fderiv.fderiv_eq];exact hupper x hx w) s f hf
  change _root_.ProbabilityTheory.variance (fun z => ∫x,f x ∂ν J z) (μ J)≤
    (C/c)*(∫z,_root_.ProbabilityTheory.variance f (ν J z) ∂μ J) at h
  rw [hμ] at h
  have ha : ∀ᵐ b ∂μ H,ν J b=ν H b := by
    filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem measurableSet_ball)] with b hb
    have hb' : ‖b‖<r := by simpa only [Metric.mem_ball,dist_zero_right] using hb
    exact hν b (by linarith)
  have hm : (fun z => ∫x,f x ∂ν J z)=ᵐ[μ H] fun z => ∫x,f x ∂ν H z := by
    filter_upwards [ha] with z hz
    rw [hz]
  have hv : (fun z => _root_.ProbabilityTheory.variance f (ν J z))=ᵐ[μ H]
      fun z => _root_.ProbabilityTheory.variance f (ν H z) := by
    filter_upwards [ha] with z hz
    rw [hz]
  rw [_root_.ProbabilityTheory.variance_congr hm,integral_congr_ae hv] at h
  exact h


end ConditionalMeanBounds

/-! ## Conditional expectation in the original field coordinates -/

section ConditionalDisintegration
open ContinuousLinearMap
open Mettapedia.ProbabilityTheory.ConditionalMoments

section BallLaws
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

omit [Measure.IsAddHaarMeasure (volume : Measure E)] in
lemma memLp_tilted_ball (r : ℝ) (H F : E → ℝ) (hF : Continuous F) (p : ENNReal) :
    MemLp F p ((volume.restrict (Metric.ball (0 : E) r)).tilted H) := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : E) r).exists_bound_of_continuousOn hF.continuousOn
  apply MemLp.of_bound hF.aestronglyMeasurable C
  filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem measurableSet_ball)] with x hx
  exact hC x (Metric.ball_subset_closedBall hx)
end BallLaws

variable {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasureSpace V] [BorelSpace V] [Measure.IsAddHaarMeasure (volume : Measure V)]

omit [DecidableEq ι] [BorelSpace V] in
/-- Reference volume on a sup-norm ball is the product of the individual
ball restrictions. -/
lemma volume_restrict_pi_ball {r : ℝ} (hr : 0<r) :
    volume.restrict (Metric.ball (0 : ι → V) r)=
      Measure.pi (fun _ : ι => volume.restrict (Metric.ball (0 : V) r)) := by
  have hs : Metric.ball (0 : ι → V) r=Set.univ.pi (fun _ : ι => Metric.ball (0 : V) r) := by
    ext A
    simp only [Metric.mem_ball,dist_zero_right,Set.mem_pi,Set.mem_univ,true_implies]
    exact pi_norm_lt_iff hr
  rw [hs]
  exact Measure.restrict_pi_pi _ _

omit [Fintype ι] [FiniteDimensional ℝ V] [MeasureSpace V] [BorelSpace V]
  [Measure.IsAddHaarMeasure (volume : Measure V)] in
lemma freezeCoordinates_freeze (s : Finset ι) (b : ι → V) (x y : s → V) :
    freezeCoordinates s (freezeCoordinates s b x) y=freezeCoordinates s b y := by
  ext i
  by_cases hi : i∈s <;> simp [freezeCoordinates_apply,hi]

omit [FiniteDimensional ℝ V] [BorelSpace V]
  [Measure.IsAddHaarMeasure (volume : Measure V)] in
lemma freezeCoordinates_closedBallSplitJoin (s : Finset ι) (r : ℝ)
    (b : Metric.closedBall (0 : {i // i∉s} → V) r)
    (x y : Metric.closedBall (0 : s → V) r) :
    freezeCoordinates s (closedBallSplitJoin s r (b,x)) y.val=closedBallSplitJoin s r (b,y) := by
  ext i
  by_cases hi : i∈s <;> simp [freezeCoordinates_apply,closedBallSplitJoin_apply,hi]

lemma contDiff_two_integral_frozen {r : ℝ} (hr : 0<r)
    (H F : (ι → V) → ℝ) (hH : ContDiff ℝ 2 H) (hF : ContDiff ℝ 2 F) (s : Finset ι) :
    ContDiff ℝ 2 (fun b => ∫x,F (freezeCoordinates s b x)
      ∂((volume.restrict (Metric.ball 0 r)).tilted (fun x => -H (freezeCoordinates s b x)))) := by
  apply contDiff_two_integral_tilted_ball
    (fun p : (ι → V) × (s → V) => H (freezeCoordinates s p.1 p.2))
    (fun p : (ι → V) × (s → V) => F (freezeCoordinates s p.1 p.2)) _ _ hr
  · simpa only [Function.comp_def,←freezeCoordinatesLinear_apply] using
      hH.comp (freezeCoordinatesLinear s).contDiff
  · simpa only [Function.comp_def,←freezeCoordinatesLinear_apply] using
      hF.comp (freezeCoordinatesLinear s).contDiff

theorem euclideanBlock_integral_fiber_ae_condExp {r : ℝ} (hr : 0<r)
    (H F : (ι → V) → ℝ) (hH : ContDiff ℝ 2 H) (hF : ContDiff ℝ 2 F)
    (s : Finset ι) :
    let μ := (volume.restrict (Metric.ball (0 : ι → V) r)).tilted (fun x => -H x)
    (fun b => ∫x,F (freezeCoordinates s b x) ∂((volume.restrict (Metric.ball 0 r)).tilted
      (fun x => -H (freezeCoordinates s b x))))=ᵐ[μ]
      μ[F | MeasurableSpace.comap (fun b (i : {i // i∉s}) => b i) inferInstance] := by
  let μ := (volume.restrict (Metric.ball (0 : ι → V) r)).tilted (fun x => -H x)
  let P : (ι → V) → ℝ := fun b => ∫x,F (freezeCoordinates s b x)
    ∂((volume.restrict (Metric.ball 0 r)).tilted (fun x => -H (freezeCoordinates s b x)))
  let out : (ι → V) → ({i // i∉s} → V) := fun b i => b i
  let m₀ : MeasurableSpace (ι → V) := inferInstance
  let m := MeasurableSpace.comap out inferInstance
  let : MeasurableSpace (ι → V) := m₀
  have hout : Continuous out := by fun_prop
  have hm : m≤(inferInstance : MeasurableSpace (ι → V)) := hout.measurable.comap_le
  have hμ : IsProbabilityMeasure μ := ball_tilted_probability H hr hH.continuous.continuousOn
  have hP : ContDiff ℝ 2 P := contDiff_two_integral_frozen hr H F hH hF s
  let ins : ({i // i∉s} → V) → (ι → V) := fun b i => if hi : i∈s then 0 else b ⟨i,hi⟩
  have hins : Continuous ins := by
    apply continuous_pi
    intro i
    by_cases hi : i∈s
    · simpa only [ins,dite_eq_left hi] using (continuous_const : Continuous (fun _ : {i // i∉s} → V => (0 : V)))
    · simpa only [ins,dite_eq_right hi] using (continuous_apply (⟨i,hi⟩ : {i // i∉s}) : Continuous (fun b : {i // i∉s} → V => b ⟨i,hi⟩))
  have hPi (b : ι → V) : P (ins (out b))=P b := by
    have he (x : s → V) : freezeCoordinates s (ins (out b)) x=freezeCoordinates s b x := by
      ext i
      by_cases hi : i∈s <;> simp [freezeCoordinates_apply,ins,out,hi]
    dsimp only [P]
    simp_rw [he]
  have hPm : StronglyMeasurable[m] P := by
    have h : Measurable[m] ((P ∘ ins) ∘ out) :=
      (hP.continuous.comp hins).measurable.comp (comap_measurable out)
    have he : (P ∘ ins) ∘ out=P := funext hPi
    rw [he] at h
    exact h.stronglyMeasurable
  let B := Metric.closedBall (0 : {i // i∉s} → V) r
  let I := Metric.closedBall (0 : s → V) r
  let νB := closedBallProbability (E := {i // i∉s} → V) r
  let νI := closedBallProbability (E := s → V) r
  have := closedBallProbability_probability (E := {i // i∉s} → V) hr
  have := closedBallProbability_probability (E := s → V) hr
  let J : B × I → ℝ := fun p => -H (closedBallSplitJoin s r p)
  let f : B × I → ℝ := fun p => F (closedBallSplitJoin s r p)
  let ν := (νB.prod νI).tilted J
  have hJ : Continuous J := hH.continuous.neg.comp (continuous_closedBallSplitJoin s r)
  have hf : Continuous f := hF.continuous.comp (continuous_closedBallSplitJoin s r)
  have hν : IsProbabilityMeasure ν := isProbabilityMeasure_tilted
    (integrable_continuous (νB.prod νI) ⟨_,hJ.rexp⟩)
  have he : MeasurePreserving (closedBallSplitJoin (V := V) s r) ν μ := by
    dsimp only [μ]
    rw [←volume_restrict_closedBall_eq_ball (0 : ι → V) hr.ne']
    exact measurePreserving_closedBallSplitJoin_tilted s hr H
  have heM : Measurable[MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace B),m]
      (closedBallSplitJoin (V := V) s r) := by
    apply measurable_comap_iff.mpr
    have h := measurable_subtype_coe.comp (comap_measurable (Prod.fst : B × I → B))
    convert h using 1
    funext p i
    simp [out,closedBallSplitJoin_apply,i.property]
  apply ae_condExp_of_comp_ae_condExp he (measurableEmbedding_closedBallSplitJoin s r)
    measurable_fst.comap_le hm heM
    ((memLp_tilted_ball r (fun x => -H x) F hF.continuous 1).integrable le_rfl)
    ((memLp_tilted_ball r (fun x => -H x) P hP.continuous 1).integrable le_rfl)
    hPm
  have h := integral_tilted_fiber_ae_condExp νB νI J f hJ hf
  apply Filter.EventuallyEq.trans ?_ h
  apply ae_of_all
  rintro ⟨b,x₀⟩
  change P (closedBallSplitJoin s r (b,x₀))=_
  dsimp only [P]
  rw [←volume_restrict_closedBall_eq_ball (0 : s → V) hr.ne',
    ←integral_closedBallProbability_tilted hr (fun x => H (freezeCoordinates s (closedBallSplitJoin s r (b,x₀)) x))
      (fun x => F (freezeCoordinates s (closedBallSplitJoin s r (b,x₀)) x))]
  simp only [freezeCoordinates_closedBallSplitJoin]
  rfl

/-- Exact conditional variance, expressed in the original field coordinates. -/
theorem euclideanBlock_integral_variance_fiber {r : ℝ} (hr : 0<r)
    (H F : (ι → V) → ℝ) (hH : ContDiff ℝ 2 H) (hF : ContDiff ℝ 2 F)
    (s : Finset ι) :
    let μ := (volume.restrict (Metric.ball (0 : ι → V) r)).tilted (fun x => -H x)
    let ν := fun b : ι → V => (volume.restrict (Metric.ball (0 : s → V) r)).tilted
      (fun x => -H (freezeCoordinates s b x))
    (∫b,_root_.ProbabilityTheory.variance (fun x => F (freezeCoordinates s b x)) (ν b) ∂μ)=
      _root_.ProbabilityTheory.variance (fun b => F b-∫x,F (freezeCoordinates s b x) ∂ν b) μ := by
  let μ := (volume.restrict (Metric.ball (0 : ι → V) r)).tilted (fun x => -H x)
  let ν := fun b : ι → V => (volume.restrict (Metric.ball (0 : s → V) r)).tilted
    (fun x => -H (freezeCoordinates s b x))
  let P : (ι → V) → ℝ := fun b => ∫x,F (freezeCoordinates s b x) ∂ν b
  have hμ : IsProbabilityMeasure μ := ball_tilted_probability H hr hH.continuous.continuousOn
  have hP : ContDiff ℝ 2 P := contDiff_two_integral_frozen hr H F hH hF s
  have hPinv (b : ι → V) (x : s → V) : P (freezeCoordinates s b x)=P b := by
    dsimp only [P,ν]
    simp_rw [freezeCoordinates_freeze]
  let out : (ι → V) → ({i // i∉s} → V) := fun b i => b i
  let m₀ : MeasurableSpace (ι → V) := inferInstance
  let m := MeasurableSpace.comap out inferInstance
  let : MeasurableSpace (ι → V) := m₀
  have hm : m≤m₀ := (show Measurable out by fun_prop).comap_le
  have hPF : P=ᵐ[μ] μ[F | m] := euclideanBlock_integral_fiber_ae_condExp hr H F hH hF s
  have hz : (∫b,F b-P b ∂μ)=0 := by
    rw [integral_sub ((memLp_tilted_ball r _ F hF.continuous 1).integrable le_rfl)
      ((memLp_tilted_ball r _ P hP.continuous 1).integrable le_rfl),
      integral_congr_ae hPF,integral_condExp hm,sub_self]
  have hR := euclideanBlock_integral_fiber_ae_condExp hr H (fun b => (F b-P b)^2)
    hH ((hF.sub hP).pow 2) s
  have hi : (∫b,∫x,(F (freezeCoordinates s b x)-P (freezeCoordinates s b x))^2 ∂ν b ∂μ)=
      ∫b,(F b-P b)^2 ∂μ := by
    rw [integral_congr_ae hR,integral_condExp hm]
  have hv (b : ι → V) : _root_.ProbabilityTheory.variance (fun x => F (freezeCoordinates s b x)) (ν b)=
      ∫x,(F (freezeCoordinates s b x)-P (freezeCoordinates s b x))^2 ∂ν b := by
    rw [_root_.ProbabilityTheory.variance_eq_integral (X := fun x => F (freezeCoordinates s b x)) (μ := ν b)
      (hF.continuous.comp (contDiff_freezeCoordinates s b (k := 2)).continuous).measurable.aemeasurable]
    simp only [hPinv]
    rfl
  dsimp only
  change (∫b,_root_.ProbabilityTheory.variance (fun x => F (freezeCoordinates s b x)) (ν b) ∂μ)=
    _root_.ProbabilityTheory.variance (fun b => F b-P b) μ
  simp_rw [hv]
  rw [hi,_root_.ProbabilityTheory.variance_eq_integral (X := fun b => F b-P b) (μ := μ)
    (hF.continuous.sub hP.continuous).measurable.aemeasurable,hz]
  simp


end ConditionalDisintegration

/-! ## Two-block approximate tensorization -/

section TwoBlockTensorization
open Mettapedia.ProbabilityTheory.ConditionalMoments
open _root_.ProbabilityTheory
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A mark depending on one coordinate block is controlled by its true
conditional variance across that block. -/
theorem euclideanBlock_variance_coordinate_le {r : ℝ} (hr : 0<r)
    (H : (ι → EuclideanSpace ℝ (Fin 3)) → ℝ) (hH : ContDiff ℝ 2 H)
    {c C : ℝ} (hc : 0<c) (hC : 0≤C)
    (hcurv : ∀x,‖x‖≤2*r→∀w,
      c*(∑i,‖w i‖^2)≤fderiv ℝ (fderiv ℝ H) x w w)
    (hupper : ∀x,‖x‖≤2*r→∀w,
      fderiv ℝ (fderiv ℝ H) x w w≤C*(∑i,‖w i‖^2))
    (s : Finset ι) (f : (s → EuclideanSpace ℝ (Fin 3)) → ℝ) (hf : ContDiff ℝ 2 f) :
    let μ := (volume.restrict (Metric.ball (0 : ι → EuclideanSpace ℝ (Fin 3)) r)).tilted (fun x => -H x)
    variance (fun b => f (fun i => b i)) μ≤(1+C/c)*
      (∫b,variance f ((volume.restrict (Metric.ball 0 r)).tilted
        (fun x => -H (freezeCoordinates s b x))) ∂μ) := by
  let μ := (volume.restrict (Metric.ball (0 : ι → EuclideanSpace ℝ (Fin 3)) r)).tilted (fun x => -H x)
  let ν := fun b : ι → EuclideanSpace ℝ (Fin 3) =>
    (volume.restrict (Metric.ball (0 : s → EuclideanSpace ℝ (Fin 3)) r)).tilted
      (fun x => -H (freezeCoordinates s b x))
  let F : (ι → EuclideanSpace ℝ (Fin 3)) → ℝ := fun b => f (fun i => b i)
  let P : (ι → EuclideanSpace ℝ (Fin 3)) → ℝ := fun b => ∫x,f x ∂ν b
  have hF : ContDiff ℝ 2 F := hf.comp (by fun_prop)
  have hμ : IsProbabilityMeasure μ := ball_tilted_probability H hr hH.continuous.continuousOn
  have he (b : ι → EuclideanSpace ℝ (Fin 3)) (x : s → EuclideanSpace ℝ (Fin 3)) :
      F (freezeCoordinates s b x)=f x := by
    dsimp only [F]
    congr 1
    funext i
    simp [freezeCoordinates_apply,i.property]
  let out : (ι → EuclideanSpace ℝ (Fin 3)) → ({i // i∉s} → EuclideanSpace ℝ (Fin 3)) := fun b i => b i
  let m₀ : MeasurableSpace (ι → EuclideanSpace ℝ (Fin 3)) := inferInstance
  let m := MeasurableSpace.comap out inferInstance
  let : MeasurableSpace (ι → EuclideanSpace ℝ (Fin 3)) := m₀
  have hm : m≤m₀ := (show Measurable out by fun_prop).comap_le
  have hPF : P=ᵐ[μ] μ[F | m] := by
    have h := euclideanBlock_integral_fiber_ae_condExp hr H F hH hF s
    simpa only [he] using h
  have hcost : (∫b,variance f (ν b) ∂μ)=variance (fun b => F b-P b) μ := by
    have h := euclideanBlock_integral_variance_fiber hr H F hH hF s
    simpa only [he] using h
  have hres : F-μ[F | m]=ᵐ[μ] fun b => F b-P b := by
    filter_upwards [hPF] with b hb
    simp only [Pi.sub_apply,hb]
  have ht := variance_sub_condExp_add (m₀ := m₀) (μ := μ) hm
    (memLp_tilted_ball r _ F hF.continuous 2)
  rw [variance_congr hres,variance_congr hPF.symm,←hcost] at ht
  have hb := euclideanBlock_variance_fiberMean_le hr H hH hc hC hcurv hupper s f hf
  change variance P μ≤(C/c)*(∫b,variance f (ν b) ∂μ) at hb
  dsimp only
  change variance F μ≤(1+C/c)*(∫b,variance f (ν b) ∂μ)
  nlinarith

/-- Two-block approximate tensorization on an actual product of balls.
The constant depends only on the upper/lower Euclidean curvature ratio. -/
theorem euclideanBlock_two_block_variance_le {r : ℝ} (hr : 0<r)
    (H F : (ι → EuclideanSpace ℝ (Fin 3)) → ℝ) (hH : ContDiff ℝ 2 H) (hF : ContDiff ℝ 2 F)
    {c C : ℝ} (hc : 0<c) (hC : 0≤C)
    (hcurv : ∀x,‖x‖≤2*r→∀w,
      c*(∑i,‖w i‖^2)≤fderiv ℝ (fderiv ℝ H) x w w)
    (hupper : ∀x,‖x‖≤2*r→∀w,
      fderiv ℝ (fderiv ℝ H) x w w≤C*(∑i,‖w i‖^2))
    (s : Finset ι) :
    let μ := (volume.restrict (Metric.ball (0 : ι → EuclideanSpace ℝ (Fin 3)) r)).tilted (fun x => -H x)
    variance F μ≤(3+2*C/c)*
      ((∫b,variance (fun x => F (freezeCoordinates s b x))
        ((volume.restrict (Metric.ball 0 r)).tilted (fun x => -H (freezeCoordinates s b x))) ∂μ)+
       (∫b,variance (fun x => F (freezeCoordinates sᶜ b x))
        ((volume.restrict (Metric.ball 0 r)).tilted (fun x => -H (freezeCoordinates sᶜ b x))) ∂μ)) := by
  let μ := (volume.restrict (Metric.ball (0 : ι → EuclideanSpace ℝ (Fin 3)) r)).tilted (fun x => -H x)
  let ν (t : Finset ι) (b : ι → EuclideanSpace ℝ (Fin 3)) :=
    (volume.restrict (Metric.ball (0 : t → EuclideanSpace ℝ (Fin 3)) r)).tilted
      (fun x => -H (freezeCoordinates t b x))
  let P : (ι → EuclideanSpace ℝ (Fin 3)) → ℝ :=
    fun b => ∫x,F (freezeCoordinates sᶜ b x) ∂ν sᶜ b
  let Q : (ι → EuclideanSpace ℝ (Fin 3)) → ℝ :=
    fun b => ∫x,P (freezeCoordinates s b x) ∂ν s b
  have hμ : IsProbabilityMeasure μ := ball_tilted_probability H hr hH.continuous.continuousOn
  have hP : ContDiff ℝ 2 P := contDiff_two_integral_frozen hr H F hH hF sᶜ
  let f : (s → EuclideanSpace ℝ (Fin 3)) → ℝ := fun x => P (insertCoordinates s x)
  have hf : ContDiff ℝ 2 f := hP.comp (insertCoordinates (V := EuclideanSpace ℝ (Fin 3)) s).contDiff
  have he (b : ι → EuclideanSpace ℝ (Fin 3)) : f (fun i => b i)=P b := by
    have he' (x : ↥(sᶜ) → EuclideanSpace ℝ (Fin 3)) :
        freezeCoordinates sᶜ (insertCoordinates s (fun i => b i)) x=freezeCoordinates sᶜ b x := by
      ext i
      by_cases hi : i∈s <;> simp [freezeCoordinates_apply,insertCoordinates_apply,hi]
    dsimp only [f,P,ν]
    simp_rw [he']
  have heF : (fun b => f (fun i => b i))=P := funext he
  have heB (b : ι → EuclideanSpace ℝ (Fin 3)) :
      (fun x : s → EuclideanSpace ℝ (Fin 3) => P (freezeCoordinates s b x))=f := by
    funext x
    have h := he (freezeCoordinates s b x)
    have hx : (fun i : s => freezeCoordinates s b x i)=x := by
      funext i;simp [freezeCoordinates_apply,i.property]
    rw [hx] at h
    exact h.symm
  have hb := euclideanBlock_variance_coordinate_le hr H hH hc hC hcurv hupper s f hf
  change variance (fun b => f (fun i => b i)) μ≤(1+C/c)*(∫b,variance f (ν s b) ∂μ) at hb
  rw [heF] at hb
  have hcost := euclideanBlock_integral_variance_fiber hr H P hH hP s
  change (∫b,variance (fun x => P (freezeCoordinates s b x)) (ν s b) ∂μ)=
    variance (fun b => P b-Q b) μ at hcost
  simp_rw [heB] at hcost
  rw [hcost] at hb
  let m₀ : MeasurableSpace (ι → EuclideanSpace ℝ (Fin 3)) := inferInstance
  let m₁ := MeasurableSpace.comap (fun (b : ι → EuclideanSpace ℝ (Fin 3)) (i : {i // i∉sᶜ}) => b i) inferInstance
  let m₂ := MeasurableSpace.comap (fun (b : ι → EuclideanSpace ℝ (Fin 3)) (i : {i // i∉s}) => b i) inferInstance
  let : MeasurableSpace (ι → EuclideanSpace ℝ (Fin 3)) := m₀
  have hm₁ : m₁≤m₀ := (show Measurable (fun (b : ι → EuclideanSpace ℝ (Fin 3)) (i : {i // i∉sᶜ}) => b i) by fun_prop).comap_le
  have hm₂ : m₂≤m₀ := (show Measurable (fun (b : ι → EuclideanSpace ℝ (Fin 3)) (i : {i // i∉s}) => b i) by fun_prop).comap_le
  have hp : P=ᵐ[μ] μ[F | m₁] := euclideanBlock_integral_fiber_ae_condExp hr H F hH hF sᶜ
  have hq : Q=ᵐ[μ] μ[P | m₂] := euclideanBlock_integral_fiber_ae_condExp hr H P hH hP s
  have hqq : Q=ᵐ[μ] μ[μ[F | m₁] | m₂] := hq.trans (condExp_congr_ae hp)
  have hres : (fun b => P b-Q b)=ᵐ[μ] μ[F | m₁]-μ[μ[F | m₁] | m₂] := by
    filter_upwards [hp,hqq] with b hb₁ hb₂
    simp only [Pi.sub_apply,hb₁,hb₂]
  rw [variance_congr hp,variance_congr hres] at hb
  have hmain := two_block_variance_le (m₀ := m₀) (μ := μ) hm₁ hm₂
    (memLp_tilted_ball r _ F hF.continuous 2) (show 0≤1+C/c by positivity) hb
  have he₁ := euclideanBlock_integral_variance_fiber hr H F hH hF sᶜ
  have he₂ := euclideanBlock_integral_variance_fiber hr H F hH hF s
  have hp₂ := euclideanBlock_integral_fiber_ae_condExp hr H F hH hF s
  have hres₁ : (fun b => F b-∫x,F (freezeCoordinates sᶜ b x) ∂ν sᶜ b)=ᵐ[μ] F-μ[F | m₁] := by
    filter_upwards [hp] with b hb
    change F b-P b=F b-μ[F | m₁] b
    rw [hb]
  have hres₂ : (fun b => F b-∫x,F (freezeCoordinates s b x) ∂ν s b)=ᵐ[μ] F-μ[F | m₂] := by
    filter_upwards [hp₂] with b hb
    change F b-(∫x,F (freezeCoordinates s b x) ∂ν s b)=F b-μ[F | m₂] b
    rw [hb]
  change (∫b,variance (fun x => F (freezeCoordinates sᶜ b x)) (ν sᶜ b) ∂μ)=
    variance (fun b => F b-∫x,F (freezeCoordinates sᶜ b x) ∂ν sᶜ b) μ at he₁
  change (∫b,variance (fun x => F (freezeCoordinates s b x)) (ν s b) ∂μ)=
    variance (fun b => F b-∫x,F (freezeCoordinates s b x) ∂ν s b) μ at he₂
  rw [variance_congr hres₁] at he₁
  rw [variance_congr hres₂] at he₂
  rw [←he₁,←he₂] at hmain
  convert hmain using 1
  ring

/-- Only a neighborhood of the working chart needs to be smooth and convex.
The global smooth representative used in the proof leaves all laws intact. -/
theorem euclideanBlock_two_block_variance_le_of_local {r R : ℝ} (hr : 0<r) (hrR : 2*r<R)
    (H F : (ι → EuclideanSpace ℝ (Fin 3)) → ℝ)
    (hH : ∀x,‖x‖<R→ContDiffAt ℝ 2 H x) (hF : ContDiff ℝ 2 F)
    {c C : ℝ} (hc : 0<c) (hC : 0≤C)
    (hcurv : ∀x,‖x‖≤2*r→∀w,
      c*(∑i,‖w i‖^2)≤fderiv ℝ (fderiv ℝ H) x w w)
    (hupper : ∀x,‖x‖≤2*r→∀w,
      fderiv ℝ (fderiv ℝ H) x w w≤C*(∑i,‖w i‖^2))
    (s : Finset ι) :
    let μ := (volume.restrict (Metric.ball (0 : ι → EuclideanSpace ℝ (Fin 3)) r)).tilted (fun x => -H x)
    variance F μ≤(3+2*C/c)*
      ((∫b,variance (fun x => F (freezeCoordinates s b x))
        ((volume.restrict (Metric.ball 0 r)).tilted (fun x => -H (freezeCoordinates s b x))) ∂μ)+
       (∫b,variance (fun x => F (freezeCoordinates sᶜ b x))
        ((volume.restrict (Metric.ball 0 r)).tilted (fun x => -H (freezeCoordinates sᶜ b x))) ∂μ)) := by
  obtain ⟨J,hJ,hJeq⟩ := exists_contDiff_extension_ball H
    (r := (2*r+R)/2) (R := R) (by linarith) (by linarith) hH
  have heq (x : ι → EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖≤2*r) : J=ᶠ[𝓝 x] H :=
    hJeq x (hx.trans_lt (by linarith))
  let μ (K : (ι → EuclideanSpace ℝ (Fin 3)) → ℝ) :=
    (volume.restrict (Metric.ball (0 : ι → EuclideanSpace ℝ (Fin 3)) r)).tilted (fun x => -K x)
  let ν (K : (ι → EuclideanSpace ℝ (Fin 3)) → ℝ) (t : Finset ι) (b : ι → EuclideanSpace ℝ (Fin 3)) :=
    (volume.restrict (Metric.ball (0 : t → EuclideanSpace ℝ (Fin 3)) r)).tilted
      (fun x => -K (freezeCoordinates t b x))
  have hμ : μ J=μ H := by
    apply tilted_congr
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hx' : ‖x‖<r := by simpa only [Metric.mem_ball,dist_zero_right] using hx
    rw [(heq x (by linarith)).self_of_nhds]
  have hν (t : Finset ι) (b : ι → EuclideanSpace ℝ (Fin 3)) (hb : ‖b‖≤2*r) : ν J t b=ν H t b := by
    apply tilted_congr
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hx' : ‖x‖<r := by simpa only [Metric.mem_ball,dist_zero_right] using hx
    have hn : ‖freezeCoordinates t b x‖≤2*r := norm_freezeCoordinates_le t b x
      (by positivity) (by linarith) (fun i _ => (norm_le_pi_norm b i).trans hb)
    rw [(heq _ hn).self_of_nhds]
  have h := euclideanBlock_two_block_variance_le hr J F hJ hF hc hC
    (by intro x hx w;rw [(heq x hx).fderiv.fderiv_eq];exact hcurv x hx w)
    (by intro x hx w;rw [(heq x hx).fderiv.fderiv_eq];exact hupper x hx w) s
  change variance F (μ J)≤(3+2*C/c)*
    ((∫b,variance (fun x => F (freezeCoordinates s b x)) (ν J s b) ∂μ J)+
      (∫b,variance (fun x => F (freezeCoordinates sᶜ b x)) (ν J sᶜ b) ∂μ J)) at h
  rw [hμ] at h
  have hi (t : Finset ι) :
      (∫b,variance (fun x => F (freezeCoordinates t b x)) (ν J t b) ∂μ H)=
        ∫b,variance (fun x => F (freezeCoordinates t b x)) (ν H t b) ∂μ H := by
    apply integral_congr_ae
    filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem measurableSet_ball)] with b hb
    have hb' : ‖b‖<r := by simpa only [Metric.mem_ball,dist_zero_right] using hb
    rw [hν t b (by linarith)]
  rw [hi,hi] at h
  exact h

/-- The same two-block constant holds after freezing any collection of
coordinates. All nested conditional potentials remain explicit. -/
theorem euclideanBlock_fiber_two_block_variance_le {r R : ℝ} (hr : 0<r) (hrR : 2*r<R)
    (H : (ι → EuclideanSpace ℝ (Fin 3)) → ℝ)
    (hH : ∀x,‖x‖<R→ContDiffAt ℝ 2 H x)
    {c C : ℝ} (hc : 0<c) (hC : 0≤C)
    (hcurv : ∀x,‖x‖≤2*r→∀w,
      c*(∑i,‖w i‖^2)≤fderiv ℝ (fderiv ℝ H) x w w)
    (hupper : ∀x,‖x‖≤2*r→∀w,
      fderiv ℝ (fderiv ℝ H) x w w≤C*(∑i,‖w i‖^2))
    (s : Finset ι) (b : ι → EuclideanSpace ℝ (Fin 3)) (hb : ∀i∉s,‖b i‖≤2*r)
    (F : (s → EuclideanSpace ℝ (Fin 3)) → ℝ) (hF : ContDiff ℝ 2 F) (t : Finset s) :
    let J := fun x => H (freezeCoordinates s b x)
    let μ := (volume.restrict (Metric.ball (0 : s → EuclideanSpace ℝ (Fin 3)) r)).tilted (fun x => -J x)
    variance F μ≤(3+2*C/c)*
      ((∫y,variance (fun x => F (freezeCoordinates t y x))
        ((volume.restrict (Metric.ball 0 r)).tilted (fun x => -J (freezeCoordinates t y x))) ∂μ)+
       (∫y,variance (fun x => F (freezeCoordinates tᶜ y x))
        ((volume.restrict (Metric.ball 0 r)).tilted (fun x => -J (freezeCoordinates tᶜ y x))) ∂μ)) := by
  have hH_on : ContDiffOn ℝ 2 H (Metric.ball 0 R) := by
    intro x hx
    exact (hH x (by simpa only [Metric.mem_ball,dist_zero_right] using hx)).contDiffWithinAt
  have hn (x : s → EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖≤2*r) :
      ‖freezeCoordinates s b x‖≤2*r := norm_freezeCoordinates_le s b x (by positivity) hx hb
  have hd (x : s → EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖≤2*r) (w : s → EuclideanSpace ℝ (Fin 3)) :
      fderiv ℝ (fderiv ℝ (fun x => H (freezeCoordinates s b x))) x w w=
        fderiv ℝ (fderiv ℝ H) (freezeCoordinates s b x) (insertCoordinates s w) (insertCoordinates s w) := by
    change fderiv ℝ (fderiv ℝ
      (fun x => H (insertCoordinates s x+(fun i => if i∈s then 0 else b i)))) x w w=_
    exact hessian_comp_affine_apply_on_open H (insertCoordinates s) _ Metric.isOpen_ball hH_on x w w
      (by simpa only [Metric.mem_ball,dist_zero_right,freezeCoordinates] using (hn x hx).trans_lt hrR)
  apply euclideanBlock_two_block_variance_le_of_local hr hrR (fun x => H (freezeCoordinates s b x)) F
    ?_ hF hc hC ?_ ?_ t
  · intro x hx
    have hx' : ‖freezeCoordinates s b x‖<R := by
      refine (norm_freezeCoordinates_le s b x (le_max_of_le_left (norm_nonneg x))
        (le_max_left _ _) (fun i hi => (hb i hi).trans (le_max_right _ _))).trans_lt ?_
      exact max_lt hx hrR
    exact (hH _ hx').comp x (contDiff_freezeCoordinates s b).contDiffAt
  · intro x hx w
    rw [hd x hx w]
    simpa only [sum_norm_sq_insertCoordinates] using hcurv _ (hn x hx) (insertCoordinates s w)
  · intro x hx w
    rw [hd x hx w]
    simpa only [sum_norm_sq_insertCoordinates] using hupper _ (hn x hx) (insertCoordinates s w)


end TwoBlockTensorization

/-! ## Balanced finite partitions and exact conditional variance budgets -/

section BalancedTensorization
open _root_.ProbabilityTheory

variable {ι κ V : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasureSpace V] [BorelSpace V] [Measure.IsAddHaarMeasure (volume : Measure V)]

omit [DecidableEq ι] [DecidableEq κ] [BorelSpace V] in
lemma measurePreserving_piCongrLeft_ball (e : κ ≃ ι) {r : ℝ} (hr : 0<r) :
    MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : ι => V) e)
      (volume.restrict (Metric.ball (0 : κ → V) r))
      (volume.restrict (Metric.ball (0 : ι → V) r)) := by
  let E := MeasurableEquiv.piCongrLeft (fun _ : ι => V) e
  have he : E ⁻¹' Metric.ball (0 : ι → V) r=Metric.ball (0 : κ → V) r := by
    ext A
    simp only [Set.mem_preimage,Metric.mem_ball,dist_zero_right,pi_norm_lt_iff hr]
    simp only [E,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply,eq_rec_constant]
    constructor
    · intro h j
      simpa only [e.symm_apply_apply] using h (e j)
    · intro h i
      exact h (e.symm i)
  have h := (volume_measurePreserving_piCongrLeft (fun _ : ι => V) e).restrict_preimage_emb
    E.measurableEmbedding (Metric.ball (0 : ι → V) r)
  rw [he] at h
  exact h

omit [Fintype ι] [FiniteDimensional ℝ V] [BorelSpace V]
  [Measure.IsAddHaarMeasure (volume : Measure V)] in
lemma freezeCoordinates_nested (s : Finset ι) (t : Finset s) (b : ι → V) (y : s → V)
    (A : t → V) :
    freezeCoordinates s b (freezeCoordinates t y A)=
      freezeCoordinates (t.map (Function.Embedding.subtype _)) (freezeCoordinates s b y)
        (MeasurableEquiv.piCongrLeft (fun _ : t.map (Function.Embedding.subtype _) => V)
          (Finset.equivMap (Function.Embedding.subtype _) t) A) := by
  let e := Finset.equivMap (Function.Embedding.subtype (fun i => i∈s)) t
  ext i
  by_cases hi : i∈s
  · by_cases ht : (⟨i,hi⟩ : s)∈t
    · have ht' : i∈t.map (Function.Embedding.subtype _) := Finset.mem_map.mpr ⟨⟨i,hi⟩,ht,rfl⟩
      simp only [freezeCoordinates_apply,dite_eq_left hi,dite_eq_left ht,dite_eq_left ht']
      simp only [MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply,eq_rec_constant]
      change A ⟨⟨i,hi⟩,ht⟩=A (e.symm ⟨i,ht'⟩)
      congr 1
      apply e.injective
      rw [e.apply_symm_apply]
      rfl
    · have ht' : i∉t.map (Function.Embedding.subtype _) := by
        intro h
        obtain ⟨j,hj,hji⟩ := Finset.mem_map.mp h
        have he : j=(⟨i,hi⟩ : s) := Subtype.ext hji
        exact ht (he ▸ hj)
      simp [freezeCoordinates_apply,hi,ht,ht']
  · have ht' : i∉t.map (Function.Embedding.subtype _) := by
      intro h
      obtain ⟨j,_,hji⟩ := Finset.mem_map.mp h
      exact hi (hji ▸ j.property)
    simp [freezeCoordinates_apply,hi,ht']

lemma variance_frozen_nested {r : ℝ} (hr : 0<r)
    (H F : (ι → V) → ℝ) (hF : Continuous F)
    (s : Finset ι) (t : Finset s) (b : ι → V) (y : s → V) :
    variance (fun A => F (freezeCoordinates s b (freezeCoordinates t y A)))
      ((volume.restrict (Metric.ball 0 r)).tilted
        (fun A => -H (freezeCoordinates s b (freezeCoordinates t y A))))=
      variance (fun A => F (freezeCoordinates (t.map (Function.Embedding.subtype _))
        (freezeCoordinates s b y) A))
        ((volume.restrict (Metric.ball 0 r)).tilted
          (fun A => -H (freezeCoordinates (t.map (Function.Embedding.subtype _))
            (freezeCoordinates s b y) A))) := by
  simp_rw [freezeCoordinates_nested]
  let T := t.map (Function.Embedding.subtype (fun i => i∈s))
  let e := MeasurableEquiv.piCongrLeft (fun _ : T => V)
    (Finset.equivMap (Function.Embedding.subtype _) t)
  exact variance_tilted_comp_equiv e (measurePreserving_piCongrLeft_ball _ hr)
    (fun A => H (freezeCoordinates T (freezeCoordinates s b y) A))
    (fun A => F (freezeCoordinates T (freezeCoordinates s b y) A))
    (hF.comp (contDiff_freezeCoordinates T (freezeCoordinates s b y) (k := 2)).continuous).measurable

lemma contDiff_two_variance_frozen {r : ℝ} (hr : 0<r)
    (H F : (ι → V) → ℝ) (hH : ContDiff ℝ 2 H) (hF : ContDiff ℝ 2 F) (s : Finset ι) :
    ContDiff ℝ 2 (fun b => variance (fun x => F (freezeCoordinates s b x))
      ((volume.restrict (Metric.ball 0 r)).tilted (fun x => -H (freezeCoordinates s b x)))) := by
  have he (b : ι → V) : variance (fun x => F (freezeCoordinates s b x))
      ((volume.restrict (Metric.ball 0 r)).tilted (fun x => -H (freezeCoordinates s b x)))=
      (∫x,(F (freezeCoordinates s b x))^2 ∂((volume.restrict (Metric.ball 0 r)).tilted
        (fun x => -H (freezeCoordinates s b x))))-
      (∫x,F (freezeCoordinates s b x) ∂((volume.restrict (Metric.ball 0 r)).tilted
        (fun x => -H (freezeCoordinates s b x))))^2 := by
    have hc := (hH.comp (contDiff_freezeCoordinates s b)).continuous
    have := ball_tilted_probability (fun x => H (freezeCoordinates s b x)) hr hc.continuousOn
    simpa only [Pi.pow_apply,Function.comp_def] using variance_eq_sub
      (memLp_tilted_ball r _ _ (hF.continuous.comp (contDiff_freezeCoordinates s b (k := 2)).continuous) 2)
  simp_rw [he]
  exact (contDiff_two_integral_frozen hr H (fun x => (F x)^2) hH (hF.pow 2) s).sub
    ((contDiff_two_integral_frozen hr H F hH hF s).pow 2)

/-- Actual conditional variance after replacing the specified coordinates. -/
def coordinateVariance (r : ℝ) (H F : (ι → V) → ℝ) (s : Finset ι) (b : ι → V) : ℝ :=
  variance (fun x => F (freezeCoordinates s b x))
    ((volume.restrict (Metric.ball 0 r)).tilted (fun x => -H (freezeCoordinates s b x)))

/-- The conditional variance averaged under the original interacting law. -/
def coordinateVarianceBudget (r : ℝ) (H F : (ι → V) → ℝ) (s : Finset ι) : ℝ :=
  ∫b,coordinateVariance r H F s b
    ∂((volume.restrict (Metric.ball (0 : ι → V) r)).tilted (fun x => -H x))

lemma integral_frozen_eq_integral {r : ℝ} (hr : 0<r)
    (H F : (ι → V) → ℝ) (hH : ContDiff ℝ 2 H) (hF : ContDiff ℝ 2 F) (s : Finset ι) :
    let μ := (volume.restrict (Metric.ball (0 : ι → V) r)).tilted (fun x => -H x)
    (∫b,∫x,F (freezeCoordinates s b x) ∂((volume.restrict (Metric.ball 0 r)).tilted
      (fun x => -H (freezeCoordinates s b x))) ∂μ)=∫b,F b ∂μ := by
  dsimp only
  rw [integral_congr_ae (euclideanBlock_integral_fiber_ae_condExp hr H F hH hF s),
    integral_condExp]
  exact (show Measurable (fun (b : ι → V) (i : {i // i∉s}) => b i) by fun_prop).comap_le

omit [FiniteDimensional ℝ V] [BorelSpace V] [Measure.IsAddHaarMeasure (volume : Measure V)] in
lemma coordinateVarianceBudget_nonneg (r : ℝ) (H F : (ι → V) → ℝ) (s : Finset ι) :
    0≤coordinateVarianceBudget r H F s := integral_nonneg (fun _ => variance_nonneg _ _)

lemma coordinateVarianceBudget_nested {r : ℝ} (hr : 0<r)
    (H F : (ι → V) → ℝ) (hH : ContDiff ℝ 2 H) (hF : ContDiff ℝ 2 F)
    (s : Finset ι) (t : Finset s) :
    (∫b,∫y,variance (fun A => F (freezeCoordinates s b (freezeCoordinates t y A)))
      ((volume.restrict (Metric.ball 0 r)).tilted
        (fun A => -H (freezeCoordinates s b (freezeCoordinates t y A))))
        ∂((volume.restrict (Metric.ball 0 r)).tilted (fun A => -H (freezeCoordinates s b A)))
        ∂((volume.restrict (Metric.ball (0 : ι → V) r)).tilted (fun x => -H x)))=
      coordinateVarianceBudget r H F (t.map (Function.Embedding.subtype _)) := by
  simp_rw [variance_frozen_nested hr H F hF.continuous]
  exact integral_frozen_eq_integral hr H
    (coordinateVariance r H F (t.map (Function.Embedding.subtype _))) hH
    (contDiff_two_variance_frozen hr H F hH hF _) s

lemma coordinateVariance_univ {r : ℝ} (hr : 0<r)
    (H F : (ι → V) → ℝ) (hF : Continuous F) (b : ι → V) :
    coordinateVariance r H F Finset.univ b=
      variance F ((volume.restrict (Metric.ball 0 r)).tilted (fun x => -H x)) := by
  let e : ↥(Finset.univ : Finset ι) ≃ ι := Equiv.ofBijective (fun i => i.val)
    ⟨Subtype.val_injective,fun i => ⟨⟨i,Finset.mem_univ i⟩,rfl⟩⟩
  let E := MeasurableEquiv.piCongrLeft (fun _ : ι => V) e
  have he (A : ↥(Finset.univ : Finset ι) → V) : freezeCoordinates Finset.univ b A=E A := by
    ext i
    simp only [freezeCoordinates_apply,Finset.mem_univ,dite_true,E,
      MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply,eq_rec_constant]
    congr 1
    apply e.injective
    rw [e.apply_symm_apply]
    rfl
  unfold coordinateVariance
  simp_rw [he]
  exact variance_tilted_comp_equiv E (measurePreserving_piCongrLeft_ball e hr) H F hF.measurable

lemma coordinateVarianceBudget_univ {r : ℝ} (hr : 0<r)
    (H F : (ι → V) → ℝ) (hH : ContDiff ℝ 2 H) (hF : Continuous F) :
    coordinateVarianceBudget r H F Finset.univ=
      variance F ((volume.restrict (Metric.ball 0 r)).tilted (fun x => -H x)) := by
  have := ball_tilted_probability H hr hH.continuous.continuousOn
  unfold coordinateVarianceBudget
  simp_rw [coordinateVariance_univ hr H F hF]
  simp

theorem coordinateVarianceBudget_split {r : ℝ} (hr : 0<r)
    (H F : (ι → EuclideanSpace ℝ (Fin 3)) → ℝ) (hH : ContDiff ℝ 2 H) (hF : ContDiff ℝ 2 F)
    {c C : ℝ} (hc : 0<c) (hC : 0≤C)
    (hcurv : ∀x,‖x‖≤2*r→∀w,c*(∑i,‖w i‖^2)≤fderiv ℝ (fderiv ℝ H) x w w)
    (hupper : ∀x,‖x‖≤2*r→∀w,fderiv ℝ (fderiv ℝ H) x w w≤C*(∑i,‖w i‖^2))
    (s : Finset ι) (t : Finset s) :
    coordinateVarianceBudget r H F s≤(3+2*C/c)*
      (coordinateVarianceBudget r H F (t.map (Function.Embedding.subtype _))+
        coordinateVarianceBudget r H F (tᶜ.map (Function.Embedding.subtype _))) := by
  let μ := (volume.restrict (Metric.ball (0 : ι → EuclideanSpace ℝ (Fin 3)) r)).tilted (fun x => -H x)
  let P (f : (ι → EuclideanSpace ℝ (Fin 3)) → ℝ) (b : ι → EuclideanSpace ℝ (Fin 3)) :=
    ∫y,f (freezeCoordinates s b y) ∂((volume.restrict (Metric.ball 0 r)).tilted
      (fun y => -H (freezeCoordinates s b y)))
  let U := coordinateVariance r H F (t.map (Function.Embedding.subtype _))
  let W := coordinateVariance r H F (tᶜ.map (Function.Embedding.subtype _))
  have hU : ContDiff ℝ 2 U := contDiff_two_variance_frozen hr H F hH hF _
  have hW : ContDiff ℝ 2 W := contDiff_two_variance_frozen hr H F hH hF _
  have hPU : ContDiff ℝ 2 (P U) := contDiff_two_integral_frozen hr H U hH hU s
  have hPW : ContDiff ℝ 2 (P W) := contDiff_two_integral_frozen hr H W hH hW s
  have hbound : ∀ᵐ b ∂μ,coordinateVariance r H F s b≤(3+2*C/c)*(P U b+P W b) := by
    filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem measurableSet_ball)] with b hb
    have hb' : ‖b‖<r := by simpa only [Metric.mem_ball,dist_zero_right] using hb
    have h := euclideanBlock_fiber_two_block_variance_le hr (R := 3*r) (by linarith) H
      (fun _ _ => hH.contDiffAt) hc hC hcurv hupper s b
      (fun i _ => (norm_le_pi_norm b i).trans (by linarith))
      (fun x => F (freezeCoordinates s b x)) (hF.comp (contDiff_freezeCoordinates s b)) t
    dsimp only at h
    simp_rw [variance_frozen_nested hr H F hF.continuous] at h
    exact h
  have hIL : Integrable (coordinateVariance r H F s) μ :=
    (memLp_tilted_ball r _ _ (contDiff_two_variance_frozen hr H F hH hF s).continuous 1).integrable le_rfl
  have hIU : Integrable (P U) μ := (memLp_tilted_ball r _ _ hPU.continuous 1).integrable le_rfl
  have hIW : Integrable (P W) μ := (memLp_tilted_ball r _ _ hPW.continuous 1).integrable le_rfl
  have h := integral_mono_ae hIL ((hIU.add hIW).const_mul (3+2*C/c)) hbound
  rw [integral_const_mul] at h
  simp only [Pi.add_apply] at h
  rw [integral_add hIU hIW] at h
  have heU : (∫b,P U b ∂μ)=coordinateVarianceBudget r H F (t.map (Function.Embedding.subtype _)) :=
    integral_frozen_eq_integral hr H U hH hU s
  have heW : (∫b,P W b ∂μ)=coordinateVarianceBudget r H F (tᶜ.map (Function.Embedding.subtype _)) :=
    integral_frozen_eq_integral hr H W hH hW s
  rw [heU,heW] at h
  exact h


omit [Fintype ι] [DecidableEq ι] in
/-- Balanced binary splitting pays once per depth. -/
lemma cost_le_sum_bitPartition (cost : Finset ι → ℝ) {K : ℝ} (hK : 0≤K)
    (hsplit : ∀s : Finset ι,∀p : ι → Prop,∀_ : DecidablePred p,
      cost s≤K*(cost (s.filter p)+cost (s.filter (fun i => ¬p i))))
    (k : ℕ) (s : Finset ι) (colour : ι → (Fin k → Bool)) :
    cost s≤K^k*(∑c : Fin k → Bool,cost (s.filter (fun i => colour i=c))) := by
  induction k generalizing s with
  | zero =>
    have he (c : Fin 0 → Bool) : s.filter (fun i => colour i=c)=s := by
      ext i
      simp [Subsingleton.elim (colour i) c]
    simp only [he,pow_zero,one_mul]
    simp
  | succ k ih =>
    let p : ι → Prop := fun i => colour i 0=true
    let ctail : ι → (Fin k → Bool) := fun i => Fin.tail (colour i)
    have h := hsplit s p inferInstance
    have h₁ := ih (s.filter p) ctail
    have h₂ := ih (s.filter (fun i => ¬p i)) ctail
    have he (b : Bool) (c : Fin k → Bool) :
        s.filter (fun i => colour i=Fin.cons b c)=
          (s.filter (fun i => colour i 0=b)).filter (fun i => ctail i=c) := by
      ext i
      simp only [Finset.mem_filter]
      have hc (f : Fin (k+1) → Bool) : f=Fin.cons b c↔f 0=b ∧ Fin.tail f=c := by
        constructor
        · rintro rfl;simp
        · rintro ⟨h₀,ht⟩
          rw [←Fin.cons_self_tail f,h₀,ht]
      simp only [hc,ctail]
      tauto
    have hneg : s.filter (fun i => ¬p i)=s.filter (fun i => colour i 0=false) := by
      ext i
      simp only [Finset.mem_filter,p]
      cases colour i 0 <;> simp
    have hsum : (∑c : Fin (k+1) → Bool,cost (s.filter (fun i => colour i=c)))=
        (∑c : Fin k → Bool,cost ((s.filter p).filter (fun i => ctail i=c)))+
        (∑c : Fin k → Bool,cost ((s.filter (fun i => ¬p i)).filter (fun i => ctail i=c))) := by
      rw [←(Fin.consEquiv (fun _ : Fin (k+1) => Bool)).sum_comp,
        Fintype.sum_prod_type]
      change (∑b : Bool,∑c : Fin k → Bool,cost (s.filter (fun i => colour i=Fin.cons b c)))=_
      simp_rw [he]
      rw [Fintype.sum_bool]
      rw [hneg]
    rw [hsum,pow_succ]
    have hh := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hK
    nlinarith

lemma coordinateVarianceBudget_filter_split {r : ℝ} (hr : 0<r)
    (H F : (ι → EuclideanSpace ℝ (Fin 3)) → ℝ) (hH : ContDiff ℝ 2 H) (hF : ContDiff ℝ 2 F)
    {c C : ℝ} (hc : 0<c) (hC : 0≤C)
    (hcurv : ∀x,‖x‖≤2*r→∀w,c*(∑i,‖w i‖^2)≤fderiv ℝ (fderiv ℝ H) x w w)
    (hupper : ∀x,‖x‖≤2*r→∀w,fderiv ℝ (fderiv ℝ H) x w w≤C*(∑i,‖w i‖^2))
    (s : Finset ι) (p : ι → Prop) [DecidablePred p] :
    coordinateVarianceBudget r H F s≤(3+2*C/c)*
      (coordinateVarianceBudget r H F (s.filter p)+
        coordinateVarianceBudget r H F (s.filter (fun i => ¬p i))) := by
  let t : Finset s := Finset.univ.filter (fun i => p i.val)
  have he : t.map (Function.Embedding.subtype _)=s.filter p := by
    ext i
    simp only [Finset.mem_map,Function.Embedding.subtype_apply,Finset.mem_filter]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨j.property,(Finset.mem_filter.mp hj).2⟩
    · rintro ⟨hi,hp⟩
      exact ⟨⟨i,hi⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,rfl⟩
  have he' : tᶜ.map (Function.Embedding.subtype _)=s.filter (fun i => ¬p i) := by
    ext i
    simp only [Finset.mem_map,Function.Embedding.subtype_apply,Finset.mem_filter]
    constructor
    · rintro ⟨j,hj,rfl⟩
      refine ⟨j.property,?_⟩
      simpa only [t,Finset.mem_compl,Finset.mem_filter,Finset.mem_univ,true_and] using hj
    · rintro ⟨hi,hp⟩
      refine ⟨⟨i,hi⟩,?_,rfl⟩
      simpa only [t,Finset.mem_compl,Finset.mem_filter,Finset.mem_univ,true_and] using hp
  simpa only [he,he'] using coordinateVarianceBudget_split hr H F hH hF hc hC hcurv hupper s t

/-- A partition encoded by `k` binary choices has a dimension-independent
approximate tensorization constant with exponent `k`. -/
theorem euclideanBlock_variance_bitPartition_le {r : ℝ} (hr : 0<r)
    (H F : (ι → EuclideanSpace ℝ (Fin 3)) → ℝ) (hH : ContDiff ℝ 2 H) (hF : ContDiff ℝ 2 F)
    {c C : ℝ} (hc : 0<c) (hC : 0≤C)
    (hcurv : ∀x,‖x‖≤2*r→∀w,c*(∑i,‖w i‖^2)≤fderiv ℝ (fderiv ℝ H) x w w)
    (hupper : ∀x,‖x‖≤2*r→∀w,fderiv ℝ (fderiv ℝ H) x w w≤C*(∑i,‖w i‖^2))
    (k : ℕ) (colour : ι → (Fin k → Bool)) :
    variance F ((volume.restrict (Metric.ball 0 r)).tilted (fun x => -H x))≤
      (3+2*C/c)^k*(∑a : Fin k → Bool,
        coordinateVarianceBudget r H F (Finset.univ.filter (fun i => colour i=a))) := by
  have h := cost_le_sum_bitPartition (coordinateVarianceBudget r H F)
    (show 0≤3+2*C/c by positivity)
    (fun s p _ => coordinateVarianceBudget_filter_split hr H F hH hF hc hC hcurv hupper s p)
    k Finset.univ colour
  rw [coordinateVarianceBudget_univ hr H F hH hF.continuous] at h
  exact h

omit [Measure.IsAddHaarMeasure (volume : Measure V)] in
lemma coordinateVarianceBudget_congr_on_ball {r : ℝ} (hr : 0≤r)
    (H J F : (ι → V) → ℝ) (he : ∀x,‖x‖≤r→H x=J x) (s : Finset ι) :
    coordinateVarianceBudget r H F s=coordinateVarianceBudget r J F s := by
  have hμ : (volume.restrict (Metric.ball (0 : ι → V) r)).tilted (fun x => -H x)=
      (volume.restrict (Metric.ball 0 r)).tilted (fun x => -J x) := by
    apply tilted_congr
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [he x (show ‖x‖≤r from (by simpa only [Metric.mem_ball,dist_zero_right] using hx : ‖x‖<r).le)]
  unfold coordinateVarianceBudget
  rw [hμ]
  apply integral_congr_ae
  filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem measurableSet_ball)] with b hb
  have hb' : ‖b‖<r := by simpa only [Metric.mem_ball,dist_zero_right] using hb
  refine congrArg (fun μ : Measure (s → V) =>
    variance (fun x => F (freezeCoordinates s b x)) μ) ?_
  apply tilted_congr
  filter_upwards [ae_restrict_mem measurableSet_ball] with A hA
  have hA' : ‖A‖<r := by simpa only [Metric.mem_ball,dist_zero_right] using hA
  rw [he _ (norm_freezeCoordinates_le s b A hr hA'.le
    (fun i _ => (norm_le_pi_norm b i).trans hb'.le))]

theorem euclideanBlock_variance_bitPartition_le_of_local {r R : ℝ} (hr : 0<r) (hrR : 2*r<R)
    (H F : (ι → EuclideanSpace ℝ (Fin 3)) → ℝ)
    (hH : ∀x,‖x‖<R→ContDiffAt ℝ 2 H x) (hF : ContDiff ℝ 2 F)
    {c C : ℝ} (hc : 0<c) (hC : 0≤C)
    (hcurv : ∀x,‖x‖≤2*r→∀w,c*(∑i,‖w i‖^2)≤fderiv ℝ (fderiv ℝ H) x w w)
    (hupper : ∀x,‖x‖≤2*r→∀w,fderiv ℝ (fderiv ℝ H) x w w≤C*(∑i,‖w i‖^2))
    (k : ℕ) (colour : ι → (Fin k → Bool)) :
    variance F ((volume.restrict (Metric.ball 0 r)).tilted (fun x => -H x))≤
      (3+2*C/c)^k*(∑a : Fin k → Bool,
        coordinateVarianceBudget r H F (Finset.univ.filter (fun i => colour i=a))) := by
  obtain ⟨J,hJ,hJeq⟩ := exists_contDiff_extension_ball H
    (r := (2*r+R)/2) (R := R) (by linarith) (by linarith) hH
  have heq (x : ι → EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖≤2*r) : J=ᶠ[𝓝 x] H :=
    hJeq x (hx.trans_lt (by linarith))
  have h := euclideanBlock_variance_bitPartition_le hr J F hJ hF hc hC
    (by intro x hx w;rw [(heq x hx).fderiv.fderiv_eq];exact hcurv x hx w)
    (by intro x hx w;rw [(heq x hx).fderiv.fderiv_eq];exact hupper x hx w) k colour
  have hμ : (volume.restrict (Metric.ball (0 : ι → EuclideanSpace ℝ (Fin 3)) r)).tilted (fun x => -J x)=
      (volume.restrict (Metric.ball 0 r)).tilted (fun x => -H x) := by
    apply tilted_congr
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hx' : ‖x‖<r := by simpa only [Metric.mem_ball,dist_zero_right] using hx
    rw [(heq x (by linarith)).self_of_nhds]
  have he (s : Finset ι) : coordinateVarianceBudget r J F s=coordinateVarianceBudget r H F s :=
    coordinateVarianceBudget_congr_on_ball hr.le J H F
      (fun x hx => (heq x (by linarith)).self_of_nhds) s
  simpa only [hμ,he] using h


end BalancedTensorization

section SquareIntegrableTensorization
open _root_.ProbabilityTheory
open Mettapedia.ProbabilityTheory.ConditionalMoments
open scoped Classical

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma coordinateVarianceBudget_eq_variance_sub_condExp {r : ℝ} (hr : 0<r)
    (H F : (ι → EuclideanSpace ℝ (Fin 3)) → ℝ) (hH : ContDiff ℝ 2 H) (hF : ContDiff ℝ 2 F)
    (s : Finset ι) :
    let μ := (volume.restrict (Metric.ball (0 : ι → EuclideanSpace ℝ (Fin 3)) r)).tilted (fun x => -H x)
    coordinateVarianceBudget r H F s=variance
      (F-μ[F | MeasurableSpace.comap (fun b (i : {i // i∉s}) => b i) inferInstance]) μ := by
  dsimp only
  unfold coordinateVarianceBudget coordinateVariance
  rw [euclideanBlock_integral_variance_fiber hr H F hH hF s]
  apply variance_congr
  filter_upwards [euclideanBlock_integral_fiber_ae_condExp hr H F hH hF s] with b hb
  simp only [Pi.sub_apply,hb]

theorem euclideanBlock_variance_condExp_bitPartition_le {r : ℝ} (hr : 0<r)
    (H : (ι → EuclideanSpace ℝ (Fin 3)) → ℝ) (hH : ContDiff ℝ 2 H)
    {c C : ℝ} (hc : 0<c) (hC : 0≤C)
    (hcurv : ∀x,‖x‖≤2*r→∀w,c*(∑i,‖w i‖^2)≤fderiv ℝ (fderiv ℝ H) x w w)
    (hupper : ∀x,‖x‖≤2*r→∀w,fderiv ℝ (fderiv ℝ H) x w w≤C*(∑i,‖w i‖^2))
    (k : ℕ) (colour : ι → (Fin k → Bool))
    (F : (ι → EuclideanSpace ℝ (Fin 3)) → ℝ)
    (hF : MemLp F 2 ((volume.restrict (Metric.ball 0 r)).tilted (fun x => -H x))) :
    let μ := (volume.restrict (Metric.ball (0 : ι → EuclideanSpace ℝ (Fin 3)) r)).tilted (fun x => -H x)
    variance F μ≤(3+2*C/c)^k*(∑a : Fin k → Bool,variance
      (F-μ[F | MeasurableSpace.comap (fun b (i : {i // i∉Finset.univ.filter (fun i => colour i=a)}) => b i)
        inferInstance]) μ) := by
  let μ := (volume.restrict (Metric.ball (0 : ι → EuclideanSpace ℝ (Fin 3)) r)).tilted (fun x => -H x)
  have := ball_tilted_probability H hr hH.continuous.continuousOn
  let m : (Fin k → Bool) → MeasurableSpace (ι → EuclideanSpace ℝ (Fin 3)) := fun a =>
    MeasurableSpace.comap (fun b (i : {i // i∉Finset.univ.filter (fun i => colour i=a)}) => b i) inferInstance
  have hm (a : Fin k → Bool) : m a≤(inferInstance : MeasurableSpace (ι → EuclideanSpace ℝ (Fin 3))) :=
    (show Measurable (fun (b : ι → EuclideanSpace ℝ (Fin 3)) (i : {i // i∉Finset.univ.filter (fun i => colour i=a)}) => b i) by fun_prop).comap_le
  apply variance_le_sum_condExp_of_smooth (ν := μ) m hm ((3+2*C/c)^k) _ F hF
  intro G hG _
  have h := euclideanBlock_variance_bitPartition_le hr H G hH hG hc hC hcurv hupper k colour
  simp_rw [coordinateVarianceBudget_eq_variance_sub_condExp hr H G hH hG] at h
  exact h

/-- Approximate tensorization for every square-integrable observable under
the actual bounded-domain law, requiring regularity only near the chart. -/
theorem euclideanBlock_variance_condExp_bitPartition_le_of_local {r R : ℝ} (hr : 0<r) (hrR : 2*r<R)
    (H : (ι → EuclideanSpace ℝ (Fin 3)) → ℝ)
    (hH : ∀x,‖x‖<R→ContDiffAt ℝ 2 H x)
    {c C : ℝ} (hc : 0<c) (hC : 0≤C)
    (hcurv : ∀x,‖x‖≤2*r→∀w,c*(∑i,‖w i‖^2)≤fderiv ℝ (fderiv ℝ H) x w w)
    (hupper : ∀x,‖x‖≤2*r→∀w,fderiv ℝ (fderiv ℝ H) x w w≤C*(∑i,‖w i‖^2))
    (k : ℕ) (colour : ι → (Fin k → Bool))
    (F : (ι → EuclideanSpace ℝ (Fin 3)) → ℝ)
    (hF : MemLp F 2 ((volume.restrict (Metric.ball 0 r)).tilted (fun x => -H x))) :
    let μ := (volume.restrict (Metric.ball (0 : ι → EuclideanSpace ℝ (Fin 3)) r)).tilted (fun x => -H x)
    variance F μ≤(3+2*C/c)^k*(∑a : Fin k → Bool,variance
      (F-μ[F | MeasurableSpace.comap (fun b (i : {i // i∉Finset.univ.filter (fun i => colour i=a)}) => b i)
        inferInstance]) μ) := by
  obtain ⟨J,hJ,hJeq⟩ := exists_contDiff_extension_ball H
    (r := (2*r+R)/2) (R := R) (by linarith) (by linarith) hH
  have heq (x : ι → EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖≤2*r) : J=ᶠ[𝓝 x] H :=
    hJeq x (hx.trans_lt (by linarith))
  have hμ : (volume.restrict (Metric.ball (0 : ι → EuclideanSpace ℝ (Fin 3)) r)).tilted (fun x => -J x)=
      (volume.restrict (Metric.ball 0 r)).tilted (fun x => -H x) := by
    apply tilted_congr
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hx' : ‖x‖<r := by simpa only [Metric.mem_ball,dist_zero_right] using hx
    rw [(heq x (by linarith)).self_of_nhds]
  have hF' : MemLp F 2 ((volume.restrict (Metric.ball 0 r)).tilted (fun x => -J x)) := by
    rw [hμ]
    exact hF
  have h := euclideanBlock_variance_condExp_bitPartition_le hr J hJ hc hC
    (by intro x hx w;rw [(heq x hx).fderiv.fderiv_eq];exact hcurv x hx w)
    (by intro x hx w;rw [(heq x hx).fderiv.fderiv_eq];exact hupper x hx w) k colour F hF'
  dsimp only at h ⊢
  rw [hμ] at h
  exact h

/-- Any finite colour labelling of cardinality `2^k` uses exactly `k`
balanced levels, independently of the number of underlying coordinates. -/
theorem euclideanBlock_variance_colours_le {r R : ℝ} (hr : 0<r) (hrR : 2*r<R)
    (H : (ι → EuclideanSpace ℝ (Fin 3)) → ℝ)
    (hH : ∀x,‖x‖<R→ContDiffAt ℝ 2 H x)
    {c C : ℝ} (hc : 0<c) (hC : 0≤C)
    (hcurv : ∀x,‖x‖≤2*r→∀w,c*(∑i,‖w i‖^2)≤fderiv ℝ (fderiv ℝ H) x w w)
    (hupper : ∀x,‖x‖≤2*r→∀w,fderiv ℝ (fderiv ℝ H) x w w≤C*(∑i,‖w i‖^2))
    (k : ℕ) (hcard : Fintype.card κ=2^k) (colour : ι → κ)
    (F : (ι → EuclideanSpace ℝ (Fin 3)) → ℝ)
    (hF : MemLp F 2 ((volume.restrict (Metric.ball 0 r)).tilted (fun x => -H x))) :
    let μ := (volume.restrict (Metric.ball (0 : ι → EuclideanSpace ℝ (Fin 3)) r)).tilted (fun x => -H x)
    variance F μ≤(3+2*C/c)^k*(∑a : κ,variance
      (F-μ[F | MeasurableSpace.comap (fun b (i : {i // i∉Finset.univ.filter (fun i => colour i=a)}) => b i)
        inferInstance]) μ) := by
  let e : κ ≃ (Fin k → Bool) := Fintype.equivOfCardEq (by simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using hcard)
  have h := euclideanBlock_variance_condExp_bitPartition_le_of_local hr hrR H hH hc hC hcurv hupper
    k (fun i => e (colour i)) F hF
  dsimp only at h ⊢
  rw [←e.sum_comp] at h
  let μ := (volume.restrict (Metric.ball (0 : ι → EuclideanSpace ℝ (Fin 3)) r)).tilted (fun x => -H x)
  let B (s : Finset ι) := variance (F-μ[F | MeasurableSpace.comap
    (fun b (i : {i // i∉s}) => b i) inferInstance]) μ
  change variance F μ≤(3+2*C/c)^k*(∑a : κ,B (Finset.univ.filter (fun i => e (colour i)=e a))) at h
  change variance F μ≤(3+2*C/c)^k*(∑a : κ,B (Finset.univ.filter (fun i => colour i=a)))
  have hs (a : κ) : Finset.univ.filter (fun i => e (colour i)=e a)=Finset.univ.filter (fun i => colour i=a) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,e.injective.eq_iff]
  simpa only [hs] using h

/-- The colour tensorization constant survives freezing any exterior in the
doubled chart; the remaining law and conditioning coordinates are explicit. -/
theorem euclideanBlock_fiber_variance_colours_le {r R : ℝ} (hr : 0<r) (hrR : 2*r<R)
    (H : (ι → EuclideanSpace ℝ (Fin 3)) → ℝ)
    (hH : ∀x,‖x‖<R→ContDiffAt ℝ 2 H x)
    {c C : ℝ} (hc : 0<c) (hC : 0≤C)
    (hcurv : ∀x,‖x‖≤2*r→∀w,c*(∑i,‖w i‖^2)≤fderiv ℝ (fderiv ℝ H) x w w)
    (hupper : ∀x,‖x‖≤2*r→∀w,fderiv ℝ (fderiv ℝ H) x w w≤C*(∑i,‖w i‖^2))
    (s : Finset ι) (b : ι → EuclideanSpace ℝ (Fin 3)) (hb : ∀i∉s,‖b i‖≤2*r)
    (k : ℕ) (hcard : Fintype.card κ=2^k) (colour : s → κ)
    (F : (s → EuclideanSpace ℝ (Fin 3)) → ℝ)
    (hF : MemLp F 2 ((volume.restrict (Metric.ball 0 r)).tilted (fun x => -H (freezeCoordinates s b x)))) :
    let μ := (volume.restrict (Metric.ball (0 : s → EuclideanSpace ℝ (Fin 3)) r)).tilted (fun x => -H (freezeCoordinates s b x))
    variance F μ≤(3+2*C/c)^k*(∑a : κ,variance
      (F-μ[F | MeasurableSpace.comap (fun y (i : {i // i∉Finset.univ.filter (fun i : s => colour i=a)}) => y i)
        inferInstance]) μ) := by
  have hH_on : ContDiffOn ℝ 2 H (Metric.ball 0 R) := by
    intro x hx
    exact (hH x (by simpa only [Metric.mem_ball,dist_zero_right] using hx)).contDiffWithinAt
  have hn (x : s → EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖≤2*r) :
      ‖freezeCoordinates s b x‖≤2*r := norm_freezeCoordinates_le s b x (by positivity) hx hb
  have hd (x : s → EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖≤2*r) (w : s → EuclideanSpace ℝ (Fin 3)) :
      fderiv ℝ (fderiv ℝ (fun x => H (freezeCoordinates s b x))) x w w=
        fderiv ℝ (fderiv ℝ H) (freezeCoordinates s b x) (insertCoordinates s w) (insertCoordinates s w) := by
    change fderiv ℝ (fderiv ℝ
      (fun x => H (insertCoordinates s x+(fun i => if i∈s then 0 else b i)))) x w w=_
    exact hessian_comp_affine_apply_on_open H (insertCoordinates s) _ Metric.isOpen_ball hH_on x w w
      (by simpa only [Metric.mem_ball,dist_zero_right,freezeCoordinates] using (hn x hx).trans_lt hrR)
  apply euclideanBlock_variance_colours_le hr hrR (fun x => H (freezeCoordinates s b x))
    ?_ hc hC ?_ ?_ k hcard colour F hF
  · intro x hx
    have hx' : ‖freezeCoordinates s b x‖<R := by
      refine (norm_freezeCoordinates_le s b x (le_max_of_le_left (norm_nonneg x))
        (le_max_left _ _) (fun i hi => (hb i hi).trans (le_max_right _ _))).trans_lt ?_
      exact max_lt hx hrR
    exact (hH _ hx').comp x (contDiff_freezeCoordinates s b).contDiffAt
  · intro x hx w
    rw [hd x hx w]
    simpa only [sum_norm_sq_insertCoordinates] using hcurv _ (hn x hx) (insertCoordinates s w)
  · intro x hx w
    rw [hd x hx w]
    simpa only [sum_norm_sq_insertCoordinates] using hupper _ (hn x hx) (insertCoordinates s w)

end SquareIntegrableTensorization

section CompactProductChart

variable {ι V : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasureSpace V] [BorelSpace V] [Measure.IsAddHaarMeasure (volume : Measure V)]

/-- Coordinatewise inclusion of the compact product chart. -/
def closedBallPiInclusion (r : ℝ) (A : ι → Metric.closedBall (0 : V) r) : ι → V :=
  fun i => (A i).val

omit [DecidableEq ι] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasureSpace V] [BorelSpace V] [Measure.IsAddHaarMeasure (volume : Measure V)] in
lemma closedBallPiInclusion_norm_le {r : ℝ} (hr : 0≤r)
    (A : ι → Metric.closedBall (0 : V) r) : ‖closedBallPiInclusion r A‖≤r := by
  rw [pi_norm_le_iff_of_nonneg hr]
  intro i
  exact (by simpa only [closedBallPiInclusion,Metric.mem_closedBall,dist_zero_right] using (A i).property)

omit [Fintype ι] [DecidableEq ι] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasureSpace V] [BorelSpace V] [Measure.IsAddHaarMeasure (volume : Measure V)] in
lemma continuous_closedBallPiInclusion (r : ℝ) :
    Continuous (closedBallPiInclusion (ι := ι) (V := V) r) := by
  apply continuous_pi
  intro i
  exact continuous_subtype_val.comp (continuous_apply i)

omit [DecidableEq ι] [Measure.IsAddHaarMeasure (volume : Measure V)] in
lemma measurableEmbedding_closedBallPiInclusion (r : ℝ) :
    MeasurableEmbedding (closedBallPiInclusion (ι := ι) (V := V) r) :=
  (Topology.IsClosedEmbedding.piMap (fun _ : ι =>
    (Metric.isClosed_closedBall : IsClosed (Metric.closedBall (0 : V) r)).isClosedEmbedding_subtypeVal)).measurableEmbedding

omit [DecidableEq ι] in
lemma measurePreserving_closedBallPiInclusion {r : ℝ} (hr : 0<r) :
    MeasurePreserving (closedBallPiInclusion (ι := ι) (V := V) r)
      (Measure.pi (fun _ : ι => closedBallProbability (E := V) r))
      ((volume.restrict (Metric.ball (0 : ι → V) r)).tilted (fun _ => 0)) := by
  have h := measurePreserving_pi (fun _ : ι => closedBallProbability (E := V) r)
    (fun _ : ι => (volume.restrict (Metric.closedBall (0 : V) r)).tilted (fun _ => 0))
    (fun _ => measurePreserving_closedBallProbability (E := V) r)
  rw [volume_restrict_closedBall_eq_ball 0 hr.ne'] at h
  rw [←Mettapedia.ProbabilityTheory.ConditionalMoments.tilted_sum_pi] at h
  simp only [Finset.sum_const_zero] at h
  rw [←volume_restrict_pi_ball hr] at h
  exact h

omit [DecidableEq ι] in
/-- The product of compact one-link charts realizes the same normalized
bounded-domain interacting measure exactly. -/
lemma measurePreserving_closedBallPiInclusion_tilted {r : ℝ} (hr : 0<r)
    (H : (ι → V) → ℝ) :
    MeasurePreserving (closedBallPiInclusion (ι := ι) (V := V) r)
      ((Measure.pi (fun _ : ι => closedBallProbability (E := V) r)).tilted
        (fun A => -H (closedBallPiInclusion r A)))
      ((volume.restrict (Metric.ball (0 : ι → V) r)).tilted (fun A => -H A)) := by
  have h := measurePreserving_tilted_embedding (measurePreserving_closedBallPiInclusion (ι := ι) (V := V) hr)
    (measurableEmbedding_closedBallPiInclusion r) H
  have hi : Integrable (fun _ : ι → V => Real.exp 0) (volume.restrict (Metric.ball 0 r)) :=
    (continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ι → V) r)).mono_set Metric.ball_subset_closedBall
  rw [tilted_tilted hi,show ((fun _ : ι → V => (0:ℝ))+(fun A => -H A))=(fun A => -H A) by ext A;simp] at h
  exact h

end CompactProductChart

section CompactRestrictionSigmaAlgebras
variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasureSpace V] [BorelSpace V]

lemma comap_closedBallPiInclusion_subtype (r : ℝ) (p : ι → Prop) [DecidablePred p] :
    MeasurableSpace.comap (closedBallPiInclusion (ι := ι) (V := V) r)
      (MeasurableSpace.comap (fun b (i : {i // p i}) => b i) inferInstance)=
    MeasurableSpace.comap (fun (b : ι → Metric.closedBall (0 : V) r) (i : {i // p i}) => b i) inferInstance := by
  rw [MeasurableSpace.comap_comp]
  change MeasurableSpace.comap (closedBallPiInclusion (ι := {i // p i}) (V := V) r ∘
    (fun (b : ι → Metric.closedBall (0 : V) r) (i : {i // p i}) => b i)) _=_
  rw [←MeasurableSpace.comap_comp,(measurableEmbedding_closedBallPiInclusion (ι := {i // p i}) (V := V) r).comap_eq]


end CompactRestrictionSigmaAlgebras

section CompactCoordinateReplacement
variable {ι V : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [Fintype ι] in
lemma closedBallPiInclusion_updateFinset (r : ℝ) (s : Finset ι)
    (b : ι → Metric.closedBall (0 : V) r) (A : s → Metric.closedBall (0 : V) r) :
    closedBallPiInclusion r (Function.updateFinset b s A)=
      freezeCoordinates s (closedBallPiInclusion r b) (closedBallPiInclusion r A) := by
  funext i
  by_cases hi : i∈s <;> simp [closedBallPiInclusion,Function.updateFinset,freezeCoordinates_apply,hi]
omit [Fintype ι] in
lemma freezeCoordinates_singleton_freeze (s : Finset ι) (b : ι → V) (j : s) (v : V) :
    freezeCoordinates {j.val} (freezeCoordinates s b 0) (fun _ => v)=
      freezeCoordinates s b (Pi.single j v) := by
  funext i
  by_cases hi : i=j.val
  · subst i
    simp [freezeCoordinates_apply,j.property]
  · by_cases hs : i∈s
    · have hj : (⟨i,hs⟩ : s)≠j := fun h => hi (congrArg Subtype.val h)
      simp [freezeCoordinates_apply,hi,hs,hj]
    · simp [freezeCoordinates_apply,hi,hs]

lemma freezeCoordinates_singleton_freeze_zero (s : Finset ι) (b : ι → V) (j : s) :
    freezeCoordinates {j.val} (freezeCoordinates s b 0) 0=freezeCoordinates s b 0 := by
  have h := freezeCoordinates_singleton_freeze s b j 0
  rw [Pi.single_zero] at h
  convert! h using 1


end CompactCoordinateReplacement

section LocalFrozenDifferentiation
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A finite frozen region has a twice differentiable normalized mean when
its integration ball and fixed exterior lie strictly inside the smoothness
domain. The derivative retains the direct contact and full score covariance. -/
theorem smooth_frozen_tilted_marked_ball_of_local {r R B : ℝ} (hr : 0<r) (hBR : max r B<R)
    (H F : (ι → EuclideanSpace ℝ (Fin 3)) → ℝ)
    (hH : ∀x,‖x‖<R→ContDiffAt ℝ 2 H x) (hF : ContDiff ℝ 2 F)
    (s : Finset ι) (b : ι → EuclideanSpace ℝ (Fin 3))
    (hb : ∀i∉s,‖b i‖≤B) :
    ContDiffAt ℝ 2 (fun y => ∫x,F (freezeCoordinates s y x)
      ∂((volume.restrict (Metric.ball 0 r)).tilted (fun x => -H (freezeCoordinates s y x)))) b ∧
    ∀w : ι → EuclideanSpace ℝ (Fin 3),
    fderiv ℝ (fun y => ∫x,F (freezeCoordinates s y x)
      ∂((volume.restrict (Metric.ball 0 r)).tilted (fun x => -H (freezeCoordinates s y x)))) b w=
      (∫x,fderiv ℝ F (freezeCoordinates s b x) (freezeCoordinates s w 0)
        ∂((volume.restrict (Metric.ball 0 r)).tilted (fun x => -H (freezeCoordinates s b x))))-
      _root_.ProbabilityTheory.covariance (fun x => F (freezeCoordinates s b x))
        (fun x => fderiv ℝ H (freezeCoordinates s b x) (freezeCoordinates s w 0))
        ((volume.restrict (Metric.ball 0 r)).tilted (fun x => -H (freezeCoordinates s b x))) := by
  let δ := (R-max r B)/4
  have hδ : 0<δ := by dsimp [δ];linarith
  have hsmall : max r B+δ<(max r B+R)/2 := by dsimp [δ];linarith
  obtain ⟨J,hJ,hJeq⟩ := exists_contDiff_extension_ball H
    (r := (max r B+R)/2) (R := R) (by linarith [le_max_left r B]) (by linarith) hH
  let L := freezeCoordinatesLinear (V := EuclideanSpace ℝ (Fin 3)) s
  let K := fun p => J (L p)
  let G := fun p => F (L p)
  have hK : ContDiff ℝ 2 K := hJ.comp L.contDiff
  have hG : ContDiff ℝ 2 G := hF.comp L.contDiff
  have hn (y : ι → EuclideanSpace ℝ (Fin 3)) (hy : ‖y-b‖<δ)
      (x : s → EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖≤r) : ‖freezeCoordinates s y x‖≤max r B+δ := by
    apply norm_freezeCoordinates_le s y x (by linarith [le_max_left r B])
      (hx.trans (by linarith [le_max_left r B]))
    intro i hi
    have hdist := norm_le_pi_norm (y-b) i
    have hn := norm_add_le (y i-b i) (b i)
    simp only [Pi.sub_apply,sub_add_cancel] at hdist hn
    linarith [hb i hi,le_max_right r B]
  have hbase (x : s → EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖≤r) :
      J=ᶠ[𝓝 (freezeCoordinates s b x)] H :=
    hJeq _ ((hn b (by simpa using hδ) x hx).trans_lt hsmall)
  have hμ (y : ι → EuclideanSpace ℝ (Fin 3)) (hy : ‖y-b‖<δ) :
      (volume.restrict (Metric.ball (0 : s → EuclideanSpace ℝ (Fin 3)) r)).tilted (fun x => -K (y,x))=
      (volume.restrict (Metric.ball 0 r)).tilted (fun x => -H (freezeCoordinates s y x)) := by
    apply tilted_congr
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hx' : ‖x‖≤r := (show ‖x‖<r by simpa only [Metric.mem_ball,dist_zero_right] using hx).le
    simpa only [K,L,freezeCoordinatesLinear_apply] using
      congrArg Neg.neg ((hJeq _ ((hn y hy x hx').trans_lt hsmall)).eq_of_nhds)
  have hmean : (fun y => ∫x,G (y,x)
        ∂((volume.restrict (Metric.ball 0 r)).tilted (fun x => -K (y,x))))=ᶠ[𝓝 b]
      (fun y => ∫x,F (freezeCoordinates s y x)
        ∂((volume.restrict (Metric.ball 0 r)).tilted (fun x => -H (freezeCoordinates s y x)))) := by
    filter_upwards [Metric.ball_mem_nhds b hδ] with y hy
    have hy' : ‖y-b‖<δ := by simpa only [Metric.mem_ball,dist_eq_norm] using hy
    rw [hμ y hy']
    simp only [G,L,freezeCoordinatesLinear_apply]
  refine ⟨?_,?_⟩
  · exact (contDiff_two_integral_tilted_ball K G hK hG hr).contDiffAt.congr_of_eventuallyEq hmean.symm
  · intro w
    have hd := fderiv_integral_tilted_marked_compact K G hK hG (isCompact_closedBall _ _)
      (fun y => closedBall_partition_pos _ (hK.continuous.comp (continuous_const.prodMk continuous_id)) hr) b w
    rw [volume_restrict_closedBall_eq_ball (0 : s → EuclideanSpace ℝ (Fin 3)) hr.ne',
      hmean.fderiv_eq] at hd
    have hkd (x : s → EuclideanSpace ℝ (Fin 3)) :
        fderiv ℝ K (b,x) (w,0)=fderiv ℝ J (freezeCoordinates s b x) (freezeCoordinates s w 0) := by
      have he := ((hJ.differentiable (by norm_num) _).hasFDerivAt.comp (b,x) L.hasFDerivAt).fderiv
      change fderiv ℝ K (b,x)=_ at he
      rw [he]
      simp only [ContinuousLinearMap.coe_comp,Function.comp_apply,L,freezeCoordinatesLinear_apply]
    have hgd (x : s → EuclideanSpace ℝ (Fin 3)) :
        fderiv ℝ G (b,x) (w,0)=fderiv ℝ F (freezeCoordinates s b x) (freezeCoordinates s w 0) := by
      have he := ((hF.differentiable (by norm_num) _).hasFDerivAt.comp (b,x) L.hasFDerivAt).fderiv
      change fderiv ℝ G (b,x)=_ at he
      rw [he]
      simp only [ContinuousLinearMap.coe_comp,Function.comp_apply,L,freezeCoordinatesLinear_apply]
    simp_rw [hgd,hkd] at hd
    rw [hμ b (by simpa using hδ)] at hd
    simp only [G,L,freezeCoordinatesLinear_apply] at hd
    apply hd.trans
    congr 1
    apply Mettapedia.ProbabilityTheory.ConditionalMoments.covariance_congr_ae _ _ _ _ (Filter.EventuallyEq.refl _ _)
    apply (tilted_absolutelyContinuous _ _).ae_le
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have he : fderiv ℝ J (freezeCoordinates s b x)=fderiv ℝ H (freezeCoordinates s b x) :=
      (hbase x (show ‖x‖≤r from (show ‖x‖<r by simpa only [Metric.mem_ball,dist_zero_right] using hx).le)).fderiv_eq
    exact congrArg (fun D => D (freezeCoordinates s w 0)) he

/-- Exact differentiation with an admissible exterior requires smoothness only
near the actual product-ball law. Both the direct mark derivative and score
covariance use that same normalized law. -/
theorem fderiv_frozen_tilted_marked_ball_of_local {r R : ℝ} (hr : 0<r) (hrR : 2*r<R)
    (H F : (ι → EuclideanSpace ℝ (Fin 3)) → ℝ)
    (hH : ∀x,‖x‖<R→ContDiffAt ℝ 2 H x) (hF : ContDiff ℝ 2 F)
    (s : Finset ι) (b : ι → EuclideanSpace ℝ (Fin 3))
    (hb : ∀i∉s,‖b i‖≤r) (w : ι → EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun y => ∫x,F (freezeCoordinates s y x)
      ∂((volume.restrict (Metric.ball 0 r)).tilted (fun x => -H (freezeCoordinates s y x)))) b w=
      (∫x,fderiv ℝ F (freezeCoordinates s b x) (freezeCoordinates s w 0)
        ∂((volume.restrict (Metric.ball 0 r)).tilted (fun x => -H (freezeCoordinates s b x))))-
      _root_.ProbabilityTheory.covariance (fun x => F (freezeCoordinates s b x))
        (fun x => fderiv ℝ H (freezeCoordinates s b x) (freezeCoordinates s w 0))
        ((volume.restrict (Metric.ball 0 r)).tilted (fun x => -H (freezeCoordinates s b x))) := by
  exact (smooth_frozen_tilted_marked_ball_of_local (B := r) hr
    (by rw [max_self];linarith) H F hH hF s b hb).2 w

/-- Local smoothness near the actual frozen product ball suffices for the
full mixed logarithmic Hessian, including its covariance correction. -/
theorem smooth_frozen_log_partition_of_local {r R B : ℝ} (hr : 0<r) (hBR : max r B<R)
    (H : (ι → EuclideanSpace ℝ (Fin 3)) → ℝ)
    (hH : ∀x,‖x‖<R→ContDiffAt ℝ 2 H x)
    (s : Finset ι) (b : ι → EuclideanSpace ℝ (Fin 3))
    (hb : ∀i∉s,‖b i‖≤B) :
    ContDiffAt ℝ 2 (fun y => -Real.log
      (∫x in Metric.ball (0 : s → EuclideanSpace ℝ (Fin 3)) r,
        Real.exp (-H (freezeCoordinates s y x)))) b ∧
    ∀u v : ι → EuclideanSpace ℝ (Fin 3),fderiv ℝ (fderiv ℝ (fun y => -Real.log
      (∫x in Metric.ball (0 : s → EuclideanSpace ℝ (Fin 3)) r,
        Real.exp (-H (freezeCoordinates s y x))))) b u v=
      (∫x,fderiv ℝ (fderiv ℝ H) (freezeCoordinates s b x)
          (freezeCoordinates s u 0) (freezeCoordinates s v 0)
        ∂((volume.restrict (Metric.ball 0 r)).tilted (fun x => -H (freezeCoordinates s b x))))-
      _root_.ProbabilityTheory.covariance
        (fun x => fderiv ℝ H (freezeCoordinates s b x) (freezeCoordinates s u 0))
        (fun x => fderiv ℝ H (freezeCoordinates s b x) (freezeCoordinates s v 0))
        ((volume.restrict (Metric.ball 0 r)).tilted (fun x => -H (freezeCoordinates s b x))) := by
  let δ := (R-max r B)/4
  have hδ : 0<δ := by dsimp [δ];linarith
  have hsmall : max r B+δ<(max r B+R)/2 := by dsimp [δ];linarith
  obtain ⟨J,hJ,hJeq⟩ := exists_contDiff_extension_ball H
    (r := (max r B+R)/2) (R := R) (by linarith [le_max_left r B]) (by linarith) hH
  let L := freezeCoordinatesLinear (V := EuclideanSpace ℝ (Fin 3)) s
  let K := fun p => J (L p)
  have hK : ContDiff ℝ 2 K := hJ.comp L.contDiff
  have hn (y : ι → EuclideanSpace ℝ (Fin 3)) (hy : ‖y-b‖<δ)
      (x : s → EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖≤r) : ‖freezeCoordinates s y x‖≤max r B+δ := by
    apply norm_freezeCoordinates_le s y x (by linarith [le_max_left r B])
      (hx.trans (by linarith [le_max_left r B]))
    intro i hi
    have hdist := norm_le_pi_norm (y-b) i
    have hn := norm_add_le (y i-b i) (b i)
    simp only [Pi.sub_apply,sub_add_cancel] at hdist hn
    linarith [hb i hi,le_max_right r B]
  have hbase (x : s → EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖≤r) :
      J=ᶠ[𝓝 (freezeCoordinates s b x)] H :=
    hJeq _ ((hn b (by simpa using hδ) x hx).trans_lt hsmall)
  have hpoint (y : ι → EuclideanSpace ℝ (Fin 3)) (hy : ‖y-b‖<δ)
      (x : s → EuclideanSpace ℝ (Fin 3)) (hx : x∈Metric.ball 0 r) :
      K (y,x)=H (freezeCoordinates s y x) := by
    have hx' : ‖x‖≤r := (show ‖x‖<r by simpa only [Metric.mem_ball,dist_zero_right] using hx).le
    simpa only [K,L,freezeCoordinatesLinear_apply] using
      (hJeq _ ((hn y hy x hx').trans_lt hsmall)).eq_of_nhds
  have hμ :
      (volume.restrict (Metric.ball (0 : s → EuclideanSpace ℝ (Fin 3)) r)).tilted (fun x => -K (b,x))=
      (volume.restrict (Metric.ball 0 r)).tilted (fun x => -H (freezeCoordinates s b x)) := by
    apply tilted_congr
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [hpoint b (by simpa using hδ) x hx]
  have hpart : (fun y => -Real.log (∫x in Metric.ball (0 : s → EuclideanSpace ℝ (Fin 3)) r,
          Real.exp (-K (y,x))))=ᶠ[𝓝 b]
      (fun y => -Real.log (∫x in Metric.ball (0 : s → EuclideanSpace ℝ (Fin 3)) r,
          Real.exp (-H (freezeCoordinates s y x)))) := by
    filter_upwards [Metric.ball_mem_nhds b hδ] with y hy
    have hy' : ‖y-b‖<δ := by simpa only [Metric.mem_ball,dist_eq_norm] using hy
    congr 2
    apply setIntegral_congr_fun measurableSet_ball
    intro x hx
    dsimp only
    rw [hpoint y hy' x hx]
  have hC : ContDiff ℝ 2 (fun y => -Real.log
      (∫x in Metric.closedBall (0 : s → EuclideanSpace ℝ (Fin 3)) r,Real.exp (-K (y,x)))) :=
    ((contDiff_two_integral_compact _ hK.neg.exp (isCompact_closedBall _ _)).log
      (fun y => (closedBall_partition_pos _
        (hK.continuous.comp (continuous_const.prodMk continuous_id)) hr).ne')).neg
  rw [volume_restrict_closedBall_eq_ball (0 : s → EuclideanSpace ℝ (Fin 3)) hr.ne'] at hC
  refine ⟨hC.contDiffAt.congr_of_eventuallyEq hpart.symm,?_⟩
  intro u v
  have hd := covariance_score_eq_hessian_sub_marginal K hK (isCompact_closedBall _ _)
    (fun y => closedBall_partition_pos _ (hK.continuous.comp (continuous_const.prodMk continuous_id)) hr) b u v
  rw [volume_restrict_closedBall_eq_ball (0 : s → EuclideanSpace ℝ (Fin 3)) hr.ne',
    hpart.fderiv.fderiv_eq] at hd
  have hkd (x : s → EuclideanSpace ℝ (Fin 3)) (w : ι → EuclideanSpace ℝ (Fin 3)) :
      fderiv ℝ K (b,x) (w,0)=fderiv ℝ J (freezeCoordinates s b x) (freezeCoordinates s w 0) := by
    have he := ((hJ.differentiable (by norm_num) _).hasFDerivAt.comp (b,x) L.hasFDerivAt).fderiv
    change fderiv ℝ K (b,x)=_ at he
    rw [he]
    simp only [ContinuousLinearMap.coe_comp,Function.comp_apply,L,freezeCoordinatesLinear_apply]
  have hkdd (x : s → EuclideanSpace ℝ (Fin 3)) :
      fderiv ℝ (fderiv ℝ K) (b,x) (u,0) (v,0)=
        fderiv ℝ (fderiv ℝ J) (freezeCoordinates s b x)
          (freezeCoordinates s u 0) (freezeCoordinates s v 0) := by
    simpa only [K,L,freezeCoordinatesLinear_apply] using
      hessian_comp_linear_apply J hJ L (b,x) (u,0) (v,0)
  simp_rw [hkd,hkdd] at hd
  rw [hμ] at hd
  have hAE : ∀ᵐ x ∂((volume.restrict (Metric.ball (0 : s → EuclideanSpace ℝ (Fin 3)) r)).tilted
      (fun x => -H (freezeCoordinates s b x))),J=ᶠ[𝓝 (freezeCoordinates s b x)] H := by
    apply (tilted_absolutelyContinuous _ _).ae_le
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact hbase x (show ‖x‖≤r from (show ‖x‖<r by simpa only [Metric.mem_ball,dist_zero_right] using hx).le)
  have hi : (∫x,fderiv ℝ (fderiv ℝ J) (freezeCoordinates s b x)
        (freezeCoordinates s u 0) (freezeCoordinates s v 0)
      ∂((volume.restrict (Metric.ball 0 r)).tilted (fun x => -H (freezeCoordinates s b x))))=
      ∫x,fderiv ℝ (fderiv ℝ H) (freezeCoordinates s b x)
        (freezeCoordinates s u 0) (freezeCoordinates s v 0)
      ∂((volume.restrict (Metric.ball 0 r)).tilted (fun x => -H (freezeCoordinates s b x))) := by
    apply integral_congr_ae
    filter_upwards [hAE] with x hx
    rw [hx.fderiv.fderiv_eq]
  have he (w : ι → EuclideanSpace ℝ (Fin 3)) :
      (fun x => fderiv ℝ J (freezeCoordinates s b x) (freezeCoordinates s w 0))=ᵐ[
        (volume.restrict (Metric.ball 0 r)).tilted (fun x => -H (freezeCoordinates s b x))]
      (fun x => fderiv ℝ H (freezeCoordinates s b x) (freezeCoordinates s w 0)) := by
    filter_upwards [hAE] with x hx
    rw [hx.fderiv_eq]
  rw [hi, Mettapedia.ProbabilityTheory.ConditionalMoments.covariance_congr_ae _ _ _ _ (he u) (he v)] at hd
  linarith only [hd]


/-- Local regularity of the exact finite-region log normalizer. -/
theorem contDiffAt_frozen_log_partition_of_local {r R B : ℝ} (hr : 0<r) (hBR : max r B<R)
    (H : (ι → EuclideanSpace ℝ (Fin 3)) → ℝ)
    (hH : ∀x,‖x‖<R→ContDiffAt ℝ 2 H x)
    (s : Finset ι) (b : ι → EuclideanSpace ℝ (Fin 3))
    (hb : ∀i∉s,‖b i‖≤B) :
    ContDiffAt ℝ 2 (fun y => -Real.log
      (∫x in Metric.ball (0 : s → EuclideanSpace ℝ (Fin 3)) r,
        Real.exp (-H (freezeCoordinates s y x)))) b :=
  (smooth_frozen_log_partition_of_local hr hBR H hH s b hb).1

/-- The mixed Hessian includes the direct action contact and the full score covariance. -/
theorem hessian_frozen_log_partition_of_local {r R B : ℝ} (hr : 0<r) (hBR : max r B<R)
    (H : (ι → EuclideanSpace ℝ (Fin 3)) → ℝ)
    (hH : ∀x,‖x‖<R→ContDiffAt ℝ 2 H x)
    (s : Finset ι) (b : ι → EuclideanSpace ℝ (Fin 3))
    (hb : ∀i∉s,‖b i‖≤B) (u v : ι → EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fderiv ℝ (fun y => -Real.log
      (∫x in Metric.ball (0 : s → EuclideanSpace ℝ (Fin 3)) r,
        Real.exp (-H (freezeCoordinates s y x))))) b u v=
      (∫x,fderiv ℝ (fderiv ℝ H) (freezeCoordinates s b x)
          (freezeCoordinates s u 0) (freezeCoordinates s v 0)
        ∂((volume.restrict (Metric.ball 0 r)).tilted (fun x => -H (freezeCoordinates s b x))))-
      _root_.ProbabilityTheory.covariance
        (fun x => fderiv ℝ H (freezeCoordinates s b x) (freezeCoordinates s u 0))
        (fun x => fderiv ℝ H (freezeCoordinates s b x) (freezeCoordinates s v 0))
        ((volume.restrict (Metric.ball 0 r)).tilted (fun x => -H (freezeCoordinates s b x))) :=
  (smooth_frozen_log_partition_of_local hr hBR H hH s b hb).2 u v

end LocalFrozenDifferentiation

section MixedIncrements
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integrating a mixed Hessian bound twice controls the finite rectangular increment. -/
theorem abs_four_point_increment_le (F : E → ℝ) (b u v : E) {M : ℝ}
    (hF : ∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,ContDiffAt ℝ 2 F (b+s•u+t•v))
    (hM : ∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,
      |fderiv ℝ (fderiv ℝ F) (b+s•u+t•v) u v|≤M) :
    |F (b+u+v)-F (b+u)-F (b+v)+F b|≤M := by
  let p (s t : ℝ) := b+s•u+t•v
  have hs (s t : ℝ) : HasDerivAt (fun z => p z t) u s := by
    simpa only [p,one_smul,id_eq] using (((hasDerivAt_id s).smul_const u).const_add b).add_const (t•v)
  have ht (s t : ℝ) : HasDerivAt (fun z => p s z) v t := by
    simpa only [p,one_smul,id_eq] using ((hasDerivAt_id t).smul_const v).const_add (b+s•u)
  have hderiv (s : ℝ) (hss : s∈Icc (0:ℝ) 1) (t : ℝ) (htt : t∈Icc (0:ℝ) 1) :
      HasDerivAt (fun z => fderiv ℝ F (p z t) v)
        (fderiv ℝ (fderiv ℝ F) (p s t) u v) s := by
    have hd := ((hF s hss t htt).fderiv_right (show (1:ℕ∞ω)+1≤2 by norm_num)).differentiableAt one_ne_zero
    have h := ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (p s t)
      hd.hasFDerivAt).comp_hasDerivAt s (hs s t)
    exact h
  have hb (t : ℝ) (htt : t∈Icc (0:ℝ) 1) :
      |fderiv ℝ F (p 1 t) v-fderiv ℝ F (p 0 t) v|≤M := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun s hss => (hderiv s hss t htt).hasDerivWithinAt)
      (fun s hss => by simpa only [Real.norm_eq_abs] using hM s ⟨hss.1,hss.2.le⟩ t htt)
    exact h
  have hdiff (t : ℝ) (htt : t∈Icc (0:ℝ) 1) :
      HasDerivAt (fun z => F (p 1 z)-F (p 0 z))
        (fderiv ℝ F (p 1 t) v-fderiv ℝ F (p 0 t) v) t :=
    (((hF 1 (by norm_num) t htt).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (ht 1 t)).sub
      (((hF 0 (by norm_num) t htt).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (ht 0 t))
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t htt => (hdiff t htt).hasDerivWithinAt)
    (fun t htt => by simpa only [Real.norm_eq_abs] using hb t ⟨htt.1,htt.2.le⟩)
  simp only [p,one_smul,zero_smul,add_zero,Real.norm_eq_abs] at h
  convert h using 1
  congr 1
  ring
end MixedIncrements

lemma norm_affine_segment_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u v : V} {r t : ℝ} (hu : ‖u‖≤r) (hv : ‖v‖≤r) (ht : t∈Set.Icc (0:ℝ) 1) :
    ‖u+t•(v-u)‖≤r := by
  rw [show u+t•(v-u)=(1-t)•u+t•v by module]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1]
  have h := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ht.2)
  have h' := mul_le_mul_of_nonneg_left hv ht.1
  nlinarith

/-- The observable need only be smooth around the actual integration domain. -/
theorem euclideanBlock_variance_le_of_local_observable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r R : ℝ} (hr : 0<r) (hrR : 2*r<R)
    (H F G : (ι → EuclideanSpace ℝ (Fin 3)) → ℝ)
    (hH : ∀x,‖x‖<R→ContDiffAt ℝ 2 H x)
    (hF : ∀x,‖x‖<R→ContDiffAt ℝ 2 F x) (hG : ContDiff ℝ 2 G)
    {c : ℝ} (hc : 0<c)
    (hcurv : ∀x,‖x‖≤2*r→∀w,
      c*(∑i,‖w i‖^2)≤fderiv ℝ (fderiv ℝ H) x w w)
    (hgrad : ∀x,‖x‖≤2*r→
      (∑i : ι × Fin 3,(fderiv ℝ F x (blockCoordinates (Pi.single i 1)))^2)≤G x) :
    _root_.ProbabilityTheory.variance F
        ((volume.restrict (Metric.ball 0 r)).tilted (fun x => -H x))≤
      (∫x,G x ∂((volume.restrict (Metric.ball 0 r)).tilted (fun x => -H x)))/c := by
  obtain ⟨J,hJ,hJeq⟩ := exists_contDiff_extension_ball F
    (r:=(2*r+R)/2) (R:=R) (by linarith) (by linarith) hF
  have heq (x : ι → EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖≤2*r) : J=ᶠ[𝓝 x] F :=
    hJeq x (hx.trans_lt (by linarith))
  have h:=euclideanBlock_variance_le hr hrR H J G hH hJ hG hc hcurv (by
    intro x hx
    rw [(heq x hx).fderiv_eq]
    exact hgrad x hx)
  have he : J=ᵐ[(volume.restrict (Metric.ball 0 r)).tilted (fun x => -H x)] F := by
    filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem measurableSet_ball)] with x hx
    have hx' : ‖x‖≤2*r := by
      have hx'' : ‖x‖<r := by simpa only [Metric.mem_ball,dist_zero_right] using hx
      linarith
    exact (heq x hx').self_of_nhds
  rwa [_root_.ProbabilityTheory.variance_congr he] at h

end Mettapedia.ProbabilityTheory.LogConcave
