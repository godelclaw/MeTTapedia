/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.ProbabilityTheory.CompactGibbsMinima
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Polynomial moments around constrained Gibbs minima

For an actual normalized Gibbs law on a product of Euclidean balls,
weighted Hessian coercivity gives local even moments around its constrained
minimum. The minimum may lie on the boundary. The original partition
function is retained throughout the marked integration-by-parts argument.

If T = sum s_i^2 |A_i-b_i|^2 and D = d sum s_i^2, then

  E (1+kappa T)^k <= product_{j<k} (D+2j+1),
  E |A_o-b_o|^(2k) <= product_{j<k} (D+2j+1)/kappa^k

when s_o=1. These are explicit polynomial moments under the stated
weighted coercivity hypothesis. They do not assert source entropy,
normalizer comparison, or preservation of coercivity under integration.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Finset Set Filter MeasureTheory
open scoped Classical Topology ContDiff RealInnerProductSpace
namespace Mettapedia.ProbabilityTheory.CompactGibbsPolynomialMoments
open LocalConvexity CompactGibbsForcing CompactGibbsMinima
variable {ι δ : Type*} [Fintype ι] [Fintype δ]

def square (s : ι→ℝ) (b A : ι→EuclideanSpace ℝ δ) : ℝ :=
  ∑i,(s i)^2*‖A i-b i‖^2

lemma square_nonneg (s : ι→ℝ) (b A : ι→EuclideanSpace ℝ δ) : 0≤square s b A :=
  sum_nonneg (fun _ _=>mul_nonneg (sq_nonneg _) (sq_nonneg _))

lemma square_eq_mass (s : ι→ℝ) (b A : ι→EuclideanSpace ℝ δ) :
    square s b A=mass (scale s (A-b)) := by
  simp only [square,mass,scale,Pi.sub_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]

lemma contDiff_square (s : ι→ℝ) (b : ι→EuclideanSpace ℝ δ) :
    ContDiff ℝ ∞ (square s b) := by
  unfold square
  exact ContDiff.sum (fun i _=>contDiff_const.mul (((contDiff_apply ℝ (fun _ : ι => EuclideanSpace ℝ δ) i).sub contDiff_const).norm_sq ℝ))

lemma square_radial_derivative (s : ι→ℝ) (b A : ι→EuclideanSpace ℝ δ) :
    fderiv ℝ (square s b) A (scale (fun i=>(s i)^2) (A-b))=
      2*∑i,(s i)^4*‖A i-b i‖^2 := by
  have hd (i : ι) : DifferentiableAt ℝ (fun X : ι→EuclideanSpace ℝ δ=>‖X i-b i‖^2) A:=by
    exact ((((contDiff_apply ℝ (fun _ : ι => EuclideanSpace ℝ δ) i).sub contDiff_const).norm_sq ℝ : ContDiff ℝ 1 _).differentiable (by norm_num) A)
  unfold square
  rw [fderiv_fun_sum (fun i _=>(hd i).const_mul ((s i)^2))]
  simp only [_root_.sum_apply]
  have hi (i : ι) :
      fderiv ℝ (fun X : ι→EuclideanSpace ℝ δ=>(s i)^2*‖X i-b i‖^2) A
        (scale (fun i=>(s i)^2) (A-b))=2*(s i)^4*‖A i-b i‖^2 := by
    have h:=(((hasFDerivAt_apply i A).sub_const (b i)).norm_sq).const_mul ((s i)^2)
    rw [h.fderiv]
    simp only [smul_apply,ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.proj_apply,scale,Pi.sub_apply,smul_eq_mul,
      innerSL_apply_apply,real_inner_smul_right,real_inner_self_eq_norm_sq]
    ring
  simp_rw [hi]
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

lemma square_radial_upper (s : ι→ℝ) (hs : ∀i,0≤s i) (hs1 : ∀i,s i≤1)
    (b A : ι→EuclideanSpace ℝ δ) :
    fderiv ℝ (square s b) A (scale (fun i=>(s i)^2) (A-b))≤2*square s b A := by
  rw [square_radial_derivative,square]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  nlinarith only [hs i,hs1 i,sq_nonneg (s i),sq_nonneg ((s i)^2),
    mul_nonneg (sq_nonneg (s i)) (show 0≤1-(s i)^2 by nlinarith only [hs i,hs1 i])]

theorem marked_radial_score {r R : ℝ} (hr : 0<r) (hrR : r<R)
    (H F : (ι→EuclideanSpace ℝ δ)→ℝ)
    (hH : ∀A,‖A‖<R→ContDiffAt ℝ 1 H A)
    (hF : ContDiff ℝ 1 F) (hFpos : ∀A,0<F A)
    (b : ι→EuclideanSpace ℝ δ) (hb : ‖b‖≤r)
    (w : ι→ℝ) (hw : ∀i,0≤w i) (hw1 : ∀i,w i≤1) :
    (∫A in Metric.closedBall 0 r,
      F A*fderiv ℝ H A (scale w (A-b))*Real.exp (-H A))≤
    ((Fintype.card δ:ℝ)*∑i,w i)*(∫A in Metric.closedBall 0 r,F A*Real.exp (-H A))+
      (∫A in Metric.closedBall 0 r,fderiv ℝ F A (scale w (A-b))*Real.exp (-H A)) := by
  let K:=Metric.closedBall (0 : ι→EuclideanSpace ℝ δ) r
  let J:=fun A=>H A-Real.log (F A)
  have hJ (A : ι→EuclideanSpace ℝ δ) (hA : ‖A‖<R) : ContDiffAt ℝ 1 J A:=
    (hH A hA).sub (hF.contDiffAt.log (hFpos A).ne')
  have he (A : ι→EuclideanSpace ℝ δ) : Real.exp (-J A)=F A*Real.exp (-H A) := by
    rw [show -J A=Real.log (F A)+(-H A) by dsimp only [J];ring,
      Real.exp_add,Real.exp_log (hFpos A)]
  have hj (A : ι→EuclideanSpace ℝ δ) (hA : ‖A‖≤r) :
      fderiv ℝ J A (scale w (A-b))*Real.exp (-J A)=
      F A*fderiv ℝ H A (scale w (A-b))*Real.exp (-H A)-
        fderiv ℝ F A (scale w (A-b))*Real.exp (-H A) := by
    rw [show fderiv ℝ J A=fderiv ℝ H A-(F A)⁻¹ • fderiv ℝ F A by
      dsimp only [J]
      rw [fderiv_fun_sub ((hH A (hA.trans_lt hrR)).differentiableAt (by norm_num))
        ((hF.differentiable (by norm_num) A).log (hFpos A).ne'),
        fderiv.log (hF.differentiable (by norm_num) A) (hFpos A).ne']]
    rw [sub_apply,smul_apply,smul_eq_mul,he]
    field_simp [(hFpos A).ne']

  have hc : ContinuousOn H K:=fun A hA=>(hH A
    ((by simpa only [K,Metric.mem_closedBall,dist_zero_right] using hA : ‖A‖≤r).trans_lt hrR)).continuousAt.continuousWithinAt
  have hd : ContinuousOn (fderiv ℝ H) K:=fun A hA=>
    ((hH A ((by simpa only [K,Metric.mem_closedBall,dist_zero_right] using hA : ‖A‖≤r).trans_lt hrR)).continuousAt_fderiv (by norm_num)).continuousWithinAt
  have hv : Continuous (fun A : ι→EuclideanSpace ℝ δ=>scale w (A-b)):=by unfold scale;fun_prop
  have hi : IntegrableOn (fun A=>F A*fderiv ℝ H A (scale w (A-b))*Real.exp (-H A)) K:=
    ((hF.continuous.continuousOn.mul (hd.clm_apply hv.continuousOn)).mul hc.neg.rexp).integrableOn_compact (isCompact_closedBall _ _)
  have hiF : IntegrableOn (fun A=>fderiv ℝ F A (scale w (A-b))*Real.exp (-H A)) K:=
    (((hF.continuous_fderiv (by norm_num)).clm_apply hv).continuousOn.mul hc.neg.rexp).integrableOn_compact (isCompact_closedBall _ _)
  have hh:=block_radial_score_at hr hrR J hJ b hb w hw hw1
  have hhj : (∫A in K,fderiv ℝ J A (scale w (A-b))*Real.exp (-J A))=
      (∫A in K,F A*fderiv ℝ H A (scale w (A-b))*Real.exp (-H A))-
      (∫A in K,fderiv ℝ F A (scale w (A-b))*Real.exp (-H A)) := by
    rw [←integral_sub hi hiF]
    apply setIntegral_congr_fun (Metric.isClosed_closedBall.measurableSet)
    intro A hA
    exact hj A (by simpa only [K,Metric.mem_closedBall,dist_zero_right] using hA)
  change (∫A in K,fderiv ℝ J A (scale w (A-b))*Real.exp (-J A))≤_ at hh
  rw [hhj] at hh
  simp_rw [he] at hh
  linarith only [hh]

theorem marked_moment {r R κ C : ℝ} (hr : 0<r) (hrR : r<R)
    (H F : (ι→EuclideanSpace ℝ δ)→ℝ)
    (hH : ∀A,‖A‖<R→ContDiffAt ℝ 2 H A)
    (hF : ContDiff ℝ 1 F) (hFpos : ∀A,0<F A)
    (b : ι→EuclideanSpace ℝ δ) (hb : ‖b‖≤r)
    (hmin : IsMinOn H (Metric.closedBall 0 r) b)
    (s : ι→ℝ) (hs : ∀i,0≤s i) (hs1 : ∀i,s i≤1)
    (hgap : ∀B,‖B‖≤r→∀v,κ*mass (scale s v)≤
      fderiv ℝ (fderiv ℝ H) B v (scale (fun i=>(s i)^2) v))
    (hmark : ∀A,‖A‖≤r→fderiv ℝ F A (scale (fun i=>(s i)^2) (A-b))≤C*F A) :
    κ*(∫A,F A*square s b A ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun A=>-H A)))≤
      ((Fintype.card δ:ℝ)*(∑i,(s i)^2)+C)*
        (∫A,F A ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun A=>-H A))) := by
  let K:=Metric.closedBall (0 : ι→EuclideanSpace ℝ δ) r
  have hK : IsCompact K:=isCompact_closedBall _ _
  have hc : ContinuousOn H K:=fun A hA=>(hH A
    ((by simpa only [K,Metric.mem_closedBall,dist_zero_right] using hA : ‖A‖≤r).trans_lt hrR)).continuousAt.continuousWithinAt
  have hd : ContinuousOn (fderiv ℝ H) K:=fun A hA=>
    ((hH A ((by simpa only [K,Metric.mem_closedBall,dist_zero_right] using hA : ‖A‖≤r).trans_lt hrR)).continuousAt_fderiv (by norm_num)).continuousWithinAt
  have hv : Continuous (fun A : ι→EuclideanSpace ℝ δ=>scale (fun i=>(s i)^2) (A-b)):=by unfold scale;fun_prop
  have hiF : IntegrableOn (fun A=>F A*Real.exp (-H A)) K:=
    (hF.continuous.continuousOn.mul hc.neg.rexp).integrableOn_compact hK
  have hiT : IntegrableOn (fun A=>F A*square s b A*Real.exp (-H A)) K:=
    ((hF.continuous.mul (contDiff_square s b).continuous).continuousOn.mul hc.neg.rexp).integrableOn_compact hK
  have hiH : IntegrableOn (fun A=>F A*fderiv ℝ H A (scale (fun i=>(s i)^2) (A-b))*Real.exp (-H A)) K:=
    ((hF.continuous.continuousOn.mul (hd.clm_apply hv.continuousOn)).mul hc.neg.rexp).integrableOn_compact hK
  have hidF : IntegrableOn (fun A=>fderiv ℝ F A (scale (fun i=>(s i)^2) (A-b))*Real.exp (-H A)) K:=
    (((hF.continuous_fderiv (by norm_num)).clm_apply hv).continuousOn.mul hc.neg.rexp).integrableOn_compact hK
  have hlower : κ*(∫A in K,F A*square s b A*Real.exp (-H A))≤
      ∫A in K,F A*fderiv ℝ H A (scale (fun i=>(s i)^2) (A-b))*Real.exp (-H A) := by
    rw [←integral_const_mul]
    apply integral_mono_ae (hiT.const_mul _) hiH
    filter_upwards [ae_restrict_mem hK.measurableSet] with A hA
    have h:=radial_coercivity_at_min hr.le hrR H hH b hb hmin s hs hs1 hgap A
      (by simpa only [K,Metric.mem_closedBall,dist_zero_right] using hA)
    rw [←square_eq_mass] at h
    have hh:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (hFpos A).le)
      (Real.exp_pos (-H A)).le
    simpa only [mul_assoc,mul_left_comm] using hh
  have hupper : (∫A in K,fderiv ℝ F A (scale (fun i=>(s i)^2) (A-b))*Real.exp (-H A))≤
      C*(∫A in K,F A*Real.exp (-H A)) := by
    rw [←integral_const_mul]
    apply integral_mono_ae hidF (hiF.const_mul _)
    filter_upwards [ae_restrict_mem hK.measurableSet] with A hA
    have h:=mul_le_mul_of_nonneg_right
      (hmark A (by simpa only [K,Metric.mem_closedBall,dist_zero_right] using hA))
      (Real.exp_pos (-H A)).le
    simpa only [mul_assoc] using h
  have hscore:=marked_radial_score hr hrR H F
    (fun A hA=>(hH A hA).of_le (by norm_num)) hF hFpos b hb
    (fun i=>(s i)^2) (fun i=>sq_nonneg _) (fun i=>by nlinarith only [hs i,hs1 i])
  have hprob : IsProbabilityMeasure ((volume.restrict K).tilted (fun A=>-H A)):=by
    dsimp only [K]
    rw [LogConcave.volume_restrict_closedBall_eq_ball _ hr.ne']
    exact LogConcave.ball_tilted_probability _ hr hc
  have hZ : 0<∫A in K,Real.exp (-H A):=LogConcave.integral_exp_pos_of_tilted_probability _ _
  simp_rw [LogConcave.integral_tilted_neg]
  rw [←mul_div_assoc,←mul_div_assoc]
  apply (div_le_div_iff_of_pos_right hZ).mpr
  dsimp only [K] at *
  linarith only [hlower,hscore,hupper]

def shifted (κ : ℝ) (s : ι→ℝ) (b A : ι→EuclideanSpace ℝ δ) : ℝ :=
  1+κ*square s b A

lemma shifted_pos {κ : ℝ} (hκ : 0≤κ) (s : ι→ℝ) (b A : ι→EuclideanSpace ℝ δ) :
    0<shifted κ s b A := by unfold shifted;positivity [square_nonneg s b A]

lemma contDiff_shifted (κ : ℝ) (s : ι→ℝ) (b : ι→EuclideanSpace ℝ δ) :
    ContDiff ℝ ∞ (shifted κ s b) := contDiff_const.add (contDiff_const.mul (contDiff_square s b))

lemma shifted_radial_upper {κ : ℝ} (hκ : 0≤κ)
    (s : ι→ℝ) (hs : ∀i,0≤s i) (hs1 : ∀i,s i≤1)
    (b A : ι→EuclideanSpace ℝ δ) (k : ℕ) :
    fderiv ℝ (fun X=>shifted κ s b X^k) A (scale (fun i=>(s i)^2) (A-b))≤
      (2*k)*shifted κ s b A^k := by
  cases k with
  | zero => simp
  | succ k =>
    have hD:=((contDiff_square s b).differentiable (by simp) A).hasFDerivAt
    have hh:=((hD.const_mul κ).const_add 1).pow (k+1)
    change fderiv ℝ (fun X=>(1+κ*square s b X)^(k+1)) A _≤_
    rw [hh.fderiv]
    simp only [Nat.add_sub_cancel,smul_apply,smul_eq_mul,nsmul_eq_mul]
    have h:=mul_le_mul_of_nonneg_left (square_radial_upper s hs hs1 b A) hκ
    have hu : κ*fderiv ℝ (square s b) A (scale (fun i=>(s i)^2) (A-b))≤
        2*shifted κ s b A := by dsimp only [shifted];nlinarith only [h]
    have hu':=mul_le_mul_of_nonneg_left hu
      (mul_nonneg (show 0≤((k+1:ℕ):ℝ) by positivity) (pow_nonneg (shifted_pos hκ s b A).le k))
    convert! hu' using 1
    simp only [shifted,pow_succ,Nat.cast_add,Nat.cast_one]
    ring

def dimension (s : ι→ℝ) : ℝ := (Fintype.card δ:ℝ)*(∑i,(s i)^2)

def budget (D : ℝ) (k : ℕ) : ℝ := ∏j∈range k,(D+2*j+1)

lemma dimension_nonneg (s : ι→ℝ) : 0≤dimension (δ:=δ) s := by
  unfold dimension
  exact mul_nonneg (by positivity) (sum_nonneg (fun _ _=>sq_nonneg _))

lemma budget_nonneg {D : ℝ} (hD : 0≤D) (k : ℕ) : 0≤budget D k :=
  prod_nonneg (fun j _=>by positivity)

theorem shifted_recursion {r R κ : ℝ} (hr : 0<r) (hrR : r<R) (hκ : 0<κ)
    (H : (ι→EuclideanSpace ℝ δ)→ℝ)
    (hH : ∀A,‖A‖<R→ContDiffAt ℝ 2 H A)
    (b : ι→EuclideanSpace ℝ δ) (hb : ‖b‖≤r)
    (hmin : IsMinOn H (Metric.closedBall 0 r) b)
    (s : ι→ℝ) (hs : ∀i,0≤s i) (hs1 : ∀i,s i≤1)
    (hgap : ∀B,‖B‖≤r→∀v,κ*mass (scale s v)≤
      fderiv ℝ (fderiv ℝ H) B v (scale (fun i=>(s i)^2) v)) (k : ℕ) :
    (∫A,shifted κ s b A^(k+1) ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun A=>-H A)))≤
      (dimension (δ:=δ) s+2*k+1)*
        (∫A,shifted κ s b A^k ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun A=>-H A))) := by
  let μ:=(volume.restrict (Metric.closedBall (0 : ι→EuclideanSpace ℝ δ) r)).tilted (fun A=>-H A)
  have h:=marked_moment hr hrR H (fun A=>shifted κ s b A^k) hH
    (((contDiff_shifted κ s b).pow k).of_le (by simp))
    (fun A=>pow_pos (shifted_pos hκ.le s b A) k) b hb hmin s hs hs1 hgap
    (fun A _=>shifted_radial_upper hκ.le s hs hs1 b A k)
  have hF : Integrable (fun A=>shifted κ s b A^k) μ:=
    ((LogConcave.memLp_tilted_compact volume (fun A=>-H A) _
      ((contDiff_shifted κ s b).continuous.pow k) (isCompact_closedBall _ _) 1).integrable le_rfl)
  have hT : Integrable (fun A=>shifted κ s b A^k*square s b A) μ:=
    ((LogConcave.memLp_tilted_compact volume (fun A=>-H A) _
      (((contDiff_shifted κ s b).continuous.pow k).mul (contDiff_square s b).continuous)
      (isCompact_closedBall _ _) 1).integrable le_rfl)
  have he (A : ι→EuclideanSpace ℝ δ) :
      shifted κ s b A^(k+1)=κ*(shifted κ s b A^k*square s b A)+shifted κ s b A^k := by
    rw [pow_succ]
    dsimp only [shifted]
    ring
  simp_rw [he]
  rw [integral_add (hT.const_mul _) hF,integral_const_mul]
  change κ*(∫A,shifted κ s b A^k*square s b A ∂μ)+(∫A,shifted κ s b A^k ∂μ)≤_
  change κ*(∫A,shifted κ s b A^k*square s b A ∂μ)≤
    (dimension (δ:=δ) s+2*k)*(∫A,shifted κ s b A^k ∂μ) at h
  linarith only [h]

theorem shifted_moment_bound {r R κ : ℝ} (hr : 0<r) (hrR : r<R) (hκ : 0<κ)
    (H : (ι→EuclideanSpace ℝ δ)→ℝ)
    (hH : ∀A,‖A‖<R→ContDiffAt ℝ 2 H A)
    (b : ι→EuclideanSpace ℝ δ) (hb : ‖b‖≤r)
    (hmin : IsMinOn H (Metric.closedBall 0 r) b)
    (s : ι→ℝ) (hs : ∀i,0≤s i) (hs1 : ∀i,s i≤1)
    (hgap : ∀B,‖B‖≤r→∀v,κ*mass (scale s v)≤
      fderiv ℝ (fderiv ℝ H) B v (scale (fun i=>(s i)^2) v)) (k : ℕ) :
    (∫A,shifted κ s b A^k ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun A=>-H A)))≤
      budget (dimension (δ:=δ) s) k := by
  induction k with
  | zero =>
    have hc : ContinuousOn H (Metric.closedBall 0 r):=fun A hA=>(hH A
      ((by simpa only [Metric.mem_closedBall,dist_zero_right] using hA : ‖A‖≤r).trans_lt hrR)).continuousAt.continuousWithinAt
    have hprob : IsProbabilityMeasure ((volume.restrict (Metric.closedBall 0 r)).tilted (fun A=>-H A)):=by
      rw [LogConcave.volume_restrict_closedBall_eq_ball _ hr.ne']
      exact LogConcave.ball_tilted_probability _ hr hc
    simp [budget]
  | succ k ih =>
    apply (shifted_recursion hr hrR hκ H hH b hb hmin s hs hs1 hgap k).trans
    have h:=mul_le_mul_of_nonneg_left ih
      (show 0≤dimension (δ:=δ) s+2*k+1 by positivity [dimension_nonneg (δ:=δ) s])
    simpa only [budget,prod_range_succ,mul_comm] using h

theorem block_power_moment_at_min {r R κ : ℝ} (hr : 0<r) (hrR : r<R) (hκ : 0<κ)
    (H : (ι→EuclideanSpace ℝ δ)→ℝ)
    (hH : ∀A,‖A‖<R→ContDiffAt ℝ 2 H A)
    (b : ι→EuclideanSpace ℝ δ) (hb : ‖b‖≤r)
    (hmin : IsMinOn H (Metric.closedBall 0 r) b)
    (s : ι→ℝ) (hs : ∀i,0≤s i) (hs1 : ∀i,s i≤1)
    (hgap : ∀B,‖B‖≤r→∀v,κ*mass (scale s v)≤
      fderiv ℝ (fderiv ℝ H) B v (scale (fun i=>(s i)^2) v)) (k : ℕ) :
    (∫A,square s b A^k ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun A=>-H A)))≤
      budget (dimension (δ:=δ) s) k/κ^k := by
  let μ:=(volume.restrict (Metric.closedBall (0 : ι→EuclideanSpace ℝ δ) r)).tilted (fun A=>-H A)
  have hF : Integrable (fun A=>shifted κ s b A^k) μ:=
    ((LogConcave.memLp_tilted_compact volume (fun A=>-H A) _
      ((contDiff_shifted κ s b).continuous.pow k) (isCompact_closedBall _ _) 1).integrable le_rfl)
  have hT : Integrable (fun A=>(κ*square s b A)^k) μ:=
    ((LogConcave.memLp_tilted_compact volume (fun A=>-H A) _
      ((continuous_const.mul (contDiff_square s b).continuous).pow k)
      (isCompact_closedBall _ _) 1).integrable le_rfl)
  have hi : (∫A,(κ*square s b A)^k ∂μ)≤∫A,shifted κ s b A^k ∂μ:=by
    apply integral_mono hT hF
    intro A
    apply pow_le_pow_left₀ (mul_nonneg hκ.le (square_nonneg s b A))
      (show κ*square s b A≤shifted κ s b A by dsimp only [shifted];linarith)
  simp_rw [mul_pow] at hi
  rw [integral_const_mul] at hi
  have h:=hi.trans (shifted_moment_bound hr hrR hκ H hH b hb hmin s hs hs1 hgap k)
  exact (le_div_iff₀ (pow_pos hκ k)).mpr (by simpa only [mul_comm] using h)

theorem coordinate_power_moment_at_min {r R κ : ℝ} (hr : 0<r) (hrR : r<R) (hκ : 0<κ)
    (H : (ι→EuclideanSpace ℝ δ)→ℝ)
    (hH : ∀A,‖A‖<R→ContDiffAt ℝ 2 H A)
    (b : ι→EuclideanSpace ℝ δ) (hb : ‖b‖≤r)
    (hmin : IsMinOn H (Metric.closedBall 0 r) b)
    (s : ι→ℝ) (hs : ∀i,0≤s i) (hs1 : ∀i,s i≤1) (o : ι) (hself : s o=1)
    (hgap : ∀B,‖B‖≤r→∀v,κ*mass (scale s v)≤
      fderiv ℝ (fderiv ℝ H) B v (scale (fun i=>(s i)^2) v)) (k : ℕ) :
    (∫A,‖A o-b o‖^(2*k) ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun A=>-H A)))≤
      budget (dimension (δ:=δ) s) k/κ^k := by
  apply le_trans _ (block_power_moment_at_min hr hrR hκ H hH b hb hmin s hs hs1 hgap k)
  apply integral_mono
    ((LogConcave.memLp_tilted_compact volume (fun A=>-H A) _ (by fun_prop)
      (isCompact_closedBall _ _) 1).integrable le_rfl)
    ((LogConcave.memLp_tilted_compact volume (fun A=>-H A) _ ((contDiff_square s b).continuous.pow k)
      (isCompact_closedBall _ _) 1).integrable le_rfl)
  intro A
  change ‖A o-b o‖^(2*k)≤square s b A^k
  rw [pow_mul]
  apply pow_le_pow_left₀ (sq_nonneg _)
  have h:=single_le_sum (fun i (_ : i∈(univ : Finset ι))=>
    mul_nonneg (sq_nonneg (s i)) (sq_nonneg ‖A i-b i‖)) (mem_univ o)
  simpa only [square,hself,one_pow,one_mul] using h

lemma budget_mono {D D' : ℝ} (hD : 0≤D) (hDD' : D≤D') (k : ℕ) :
    budget D k≤budget D' k := by
  exact prod_le_prod₀ (fun j _=>by positivity) (fun j _=>by linarith)

lemma budget_three (D : ℝ) : budget D 3=(D+1)*(D+3)*(D+5) := by
  simp only [budget,prod_range_succ,prod_range_zero,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  ring

/-- A conservative power bound for moving a moment to another reference. -/
lemma norm_add_pow_le {E : Type*} [SeminormedAddCommGroup E]
    (x y : E) (k : ℕ) : ‖x+y‖^k≤(2:ℝ)^k*(‖x‖^k+‖y‖^k) := by
  have hh : ‖x+y‖≤2*max ‖x‖ ‖y‖:=
    (norm_add_le x y).trans (by linarith [le_max_left ‖x‖ ‖y‖,le_max_right ‖x‖ ‖y‖])
  have hpow:=pow_le_pow_left₀ (norm_nonneg (x+y)) hh k
  have hm : (max ‖x‖ ‖y‖)^k≤‖x‖^k+‖y‖^k := by
    rcases le_total ‖x‖ ‖y‖ with h|h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (pow_nonneg (norm_nonneg x) k)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (pow_nonneg (norm_nonneg y) k)
  rw [mul_pow] at hpow
  exact hpow.trans (mul_le_mul_of_nonneg_left hm (pow_nonneg (by norm_num) k))

/-- A local supremum-norm moment costs only the number of selected coordinates. -/
lemma pi_norm_pow_le_sum {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    (A : ι→E) (k : ℕ) (hk : k≠0) : ‖A‖^k≤∑i,‖A i‖^k := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    let :=h
    have hA : A=0:=Subsingleton.elim _ _
    rw [hA]
    simp [hk]
  | inr h =>
    obtain ⟨i,hi,he⟩:=Finset.exists_mem_eq_sup univ univ_nonempty (fun i=>‖A i‖₊)
    have hn : ‖A‖=‖A i‖:=by simp only [Pi.norm_def,he,coe_nnnorm]
    rw [hn]
    exact single_le_sum (fun j _=>pow_nonneg (norm_nonneg (A j)) k) (mem_univ i)

end Mettapedia.ProbabilityTheory.CompactGibbsPolynomialMoments
