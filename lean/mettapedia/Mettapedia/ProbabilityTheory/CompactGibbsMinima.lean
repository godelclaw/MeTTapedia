/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.ProbabilityTheory.CompactGibbsForcing

/-!
# Local moments around constrained Gibbs minima

On a product of Euclidean balls, a constrained minimum supplies the
nonnegative weighted inward derivative needed for radial coercivity.
The minimum may lie on the boundary. Weighted Hessian coercivity kappa
therefore gives E sum s_i^2 |A_i-b_i|^2 <= d/kappa sum s_i^2,
without a reference-force cost or an interior-stationarity assumption.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Finset Set Filter MeasureTheory
open scoped Classical Topology ContDiff
namespace Mettapedia.ProbabilityTheory.CompactGibbsMinima
open CompactGibbsLocalization CompactGibbsForcing LocalConvexity
variable {ι δ : Type*} [Fintype ι] [Fintype δ]
lemma minimum_weighted_direction_nonneg {r : ℝ} (hr : 0≤r)
    (H : (ι→EuclideanSpace ℝ δ)→ℝ) (b A : ι→EuclideanSpace ℝ δ)
    (hb : ‖b‖≤r) (hA : ‖A‖≤r)
    (hmin : IsMinOn H (Metric.closedBall 0 r) b) (hH : DifferentiableAt ℝ H b)
    (w : ι→ℝ) (hw : ∀i,0≤w i) (hw1 : ∀i,w i≤1) :
    0≤fderiv ℝ H b (scale w (A-b)) := by
  let c:=b+scale w (A-b)
  have hc : ‖c‖≤r := by
    apply (pi_norm_le_iff_of_nonneg hr).mpr
    intro i
    exact LogConcave.norm_affine_segment_le ((norm_le_pi_norm b i).trans hb)
      ((norm_le_pi_norm A i).trans hA) ⟨hw i,hw1 i⟩
  have hh:=hmin.localize.hasFDerivWithinAt_nonneg hH.hasFDerivAt.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset
      ((convex_closedBall (0 : ι→EuclideanSpace ℝ δ) r).segment_subset
        (by simpa only [Metric.mem_closedBall,dist_zero_right] using hb)
        (by simpa only [Metric.mem_closedBall,dist_zero_right] using hc)))
  simpa only [c,add_sub_cancel_left] using hh

lemma radial_coercivity_at_min {r R κ : ℝ} (hr : 0≤r) (hrR : r<R)
    (H : (ι→EuclideanSpace ℝ δ)→ℝ)
    (hH : ∀A,‖A‖<R→ContDiffAt ℝ 2 H A)
    (b : ι→EuclideanSpace ℝ δ) (hb : ‖b‖≤r)
    (hmin : IsMinOn H (Metric.closedBall 0 r) b)
    (s : ι→ℝ) (hs : ∀i,0≤s i) (hs1 : ∀i,s i≤1)
    (hgap : ∀B,‖B‖≤r→∀v,κ*mass (scale s v)≤
      fderiv ℝ (fderiv ℝ H) B v (scale (fun i=>(s i)^2) v))
    (A : ι→EuclideanSpace ℝ δ) (hA : ‖A‖≤r) :
    κ*mass (scale s (A-b))≤fderiv ℝ H A (scale (fun i=>(s i)^2) (A-b)) := by
  have hseg (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : ‖b+t • (A-b)‖≤r :=
    LogConcave.norm_affine_segment_le hb hA ht
  have h:=weighted_gradient_lower_from H s b (A-b)
    (fun t ht=>hH _ ((hseg t ht).trans_lt hrR))
    (fun t ht=>hgap _ (hseg t ht) (A-b))
  have hf:=minimum_weighted_direction_nonneg hr H b A hb hA hmin
    ((hH b (hb.trans_lt hrR)).differentiableAt (by norm_num))
    (fun i=>(s i)^2) (fun i=>sq_nonneg _) (fun i=>by nlinarith only [hs i,hs1 i])
  rw [add_sub_cancel] at h
  linarith only [h,hf]

theorem block_weighted_moment_at_min {r R κ : ℝ} (hr : 0<r) (hrR : r<R) (hκ : 0<κ)
    (H : (ι→EuclideanSpace ℝ δ)→ℝ)
    (hH : ∀A,‖A‖<R→ContDiffAt ℝ 2 H A)
    (b : ι→EuclideanSpace ℝ δ) (hb : ‖b‖≤r)
    (hmin : IsMinOn H (Metric.closedBall 0 r) b)
    (s : ι→ℝ) (hs : ∀i,0≤s i) (hs1 : ∀i,s i≤1)
    (hgap : ∀B,‖B‖≤r→∀v,κ*mass (scale s v)≤
      fderiv ℝ (fderiv ℝ H) B v (scale (fun i=>(s i)^2) v)) :
    (∫A,mass (scale s (A-b)) ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun A=>-H A)))≤
      ((Fintype.card δ:ℝ)/κ)*(∑i,(s i)^2) := by
  let K:=Metric.closedBall (0 : ι→EuclideanSpace ℝ δ) r
  have hK : IsCompact K:=isCompact_closedBall _ _
  have hcont : ContinuousOn H K:=by
    intro A hA
    exact (hH A ((by simpa only [K,Metric.mem_closedBall,dist_zero_right] using hA : ‖A‖≤r).trans_lt hrR)).continuousAt.continuousWithinAt
  have hd : ContinuousOn (fderiv ℝ H) K:=by
    intro A hA
    exact ((hH A ((by simpa only [K,Metric.mem_closedBall,dist_zero_right] using hA : ‖A‖≤r).trans_lt hrR)).fderiv_right (by norm_num : (1:ℕ∞ω)+1≤2)).continuousAt.continuousWithinAt
  have hm : Continuous (fun A : ι→EuclideanSpace ℝ δ=>mass (scale s (A-b))):=by
    unfold mass scale
    fun_prop
  have hmass : IntegrableOn (fun A=>mass (scale s (A-b))*Real.exp (-H A)) K:=
    (hm.continuousOn.mul hcont.neg.rexp).integrableOn_compact hK
  have hrad : IntegrableOn (fun A=>fderiv ℝ H A (scale (fun i=>(s i)^2) (A-b))*Real.exp (-H A)) K:=by
    have hscont : Continuous (fun A : ι→EuclideanSpace ℝ δ=>scale (fun i=>(s i)^2) (A-b)):=by
      unfold scale
      fun_prop
    exact ((hd.clm_apply hscont.continuousOn).mul hcont.neg.rexp).integrableOn_compact hK
  have hi : κ*(∫A in K,mass (scale s (A-b))*Real.exp (-H A))≤
      ∫A in K,fderiv ℝ H A (scale (fun i=>(s i)^2) (A-b))*Real.exp (-H A):=by
    rw [←integral_const_mul]
    apply integral_mono_ae (hmass.const_mul _) hrad
    filter_upwards [ae_restrict_mem hK.measurableSet] with A hA
    have h:=mul_le_mul_of_nonneg_right
      (radial_coercivity_at_min hr.le hrR H hH b hb hmin s hs hs1 hgap A
        (by simpa only [K,Metric.mem_closedBall,dist_zero_right] using hA))
      (Real.exp_pos (-H A)).le
    simpa only [mul_assoc] using h
  have hscore:=block_radial_score_at hr hrR H (fun A hA=>(hH A hA).of_le (by norm_num)) b hb
    (fun i=>(s i)^2) (fun i=>sq_nonneg _) (fun i=>by nlinarith only [hs i,hs1 i])
  have hprob : IsProbabilityMeasure ((volume.restrict K).tilted (fun A=>-H A)):=by
    dsimp only [K]
    rw [LogConcave.volume_restrict_closedBall_eq_ball _ hr.ne']
    exact LogConcave.ball_tilted_probability _ hr hcont
  have hZ : 0<∫A in K,Real.exp (-H A):=LogConcave.integral_exp_pos_of_tilted_probability _ _
  rw [LogConcave.integral_tilted_neg]
  apply (div_le_iff₀ hZ).mpr
  apply (mul_le_mul_iff_right₀ hκ).mp
  have hh:=hi.trans hscore
  convert! hh using 1
  field_simp
  rfl

theorem block_coordinate_moment_at_min {r R κ : ℝ} (hr : 0<r) (hrR : r<R) (hκ : 0<κ)
    (H : (ι→EuclideanSpace ℝ δ)→ℝ)
    (hH : ∀A,‖A‖<R→ContDiffAt ℝ 2 H A)
    (b : ι→EuclideanSpace ℝ δ) (hb : ‖b‖≤r)
    (hmin : IsMinOn H (Metric.closedBall 0 r) b)
    (s : ι→ℝ) (hs : ∀i,0≤s i) (hs1 : ∀i,s i≤1) (o : ι) (hself : s o=1)
    (hgap : ∀B,‖B‖≤r→∀v,κ*mass (scale s v)≤
      fderiv ℝ (fderiv ℝ H) B v (scale (fun i=>(s i)^2) v)) :
    (∫A,‖A o-b o‖^2 ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun A=>-H A)))≤
      ((Fintype.card δ:ℝ)/κ)*(∑i,(s i)^2) := by
  apply le_trans _ (block_weighted_moment_at_min hr hrR hκ H hH b hb hmin s hs hs1 hgap)
  have hK:=isCompact_closedBall (0 : ι→EuclideanSpace ℝ δ) r
  apply integral_mono
    ((LogConcave.memLp_tilted_compact volume (fun A=>-H A) _ (by fun_prop) hK 1).integrable le_rfl)
    ((LogConcave.memLp_tilted_compact volume (fun A=>-H A) _ (by unfold mass scale;fun_prop) hK 1).integrable le_rfl)
  intro A
  have hh:=Finset.single_le_sum (fun i (_ : i∈(univ : Finset ι))=>sq_nonneg ‖scale s (A-b) i‖) (mem_univ o)
  simpa only [mass,scale,hself,one_smul,Pi.sub_apply] using hh

end Mettapedia.ProbabilityTheory.CompactGibbsMinima
