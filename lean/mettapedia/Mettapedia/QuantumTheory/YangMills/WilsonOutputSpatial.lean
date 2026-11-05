/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonPosteriorSpatial
import Mettapedia.QuantumTheory.YangMills.WilsonLogChartContact

/-!
# Spatial entries of the actual logarithmic Wilson output Hessian

The input region and exterior remain fixed while the output logarithms
vary. The exact Hessian is the posterior expectation of the diagonal
output contact minus the mixed posterior score covariance. The posterior
spatial estimate pays the covariance with a constant of order beta.
All normalized kernel factors remain in the posterior. With g the fixed
conditional center gap, U=upperBudget+g/4, u=1/(4096*(3+8*U/g)^12),
and eta=u/64, the mixed covariance is bounded by

  (9216*beta/g)*exp(u/2)*exp(-2*eta*dist(l,k)).

The contact costs at most 24*beta and occurs only at l=k. The spatial
row is therefore bounded by beta times

  24+(9216/g)*exp(u/2)*exponentialVolumeBound(4,eta).

All inherited Chart hypotheses remain. In addition, the output chord
from the retained field is at most delta<=g/2304, 2*r<=1, and the fixed
exterior and output logarithms have norm at most one. Constants precede
these data. This is a regular-input result, not a full-Haar or iterated
source estimate.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Finset MeasureTheory Set
open scoped Classical Quaternion Topology ContDiff InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonOutputSpatial
open StrongCouplingCrossing SU2WilsonCoordinates SU2WilsonAveragedBlock
open SU2WilsonAveragedRooted SU2WilsonAveragedSmallFieldHessian SU2WilsonAveragedPaths
open WilsonRegularCovariance WilsonRegularComparison WilsonRegularOutput WilsonRegularSchur
open WilsonFixedChartSchur WilsonLogChartContact WilsonConditionalThird
open WilsonPosteriorSpatial (meanFunction)
open Mettapedia.ProbabilityTheory LogConcave LocalConvexity
open Mettapedia.Analysis
open _root_.ProbabilityTheory

abbrev Output (R : Chart) := Link 4 R.n→Vector
def firstQuaternion (R : Chart) (B : Output R) (l : Link 4 R.n) (a : Vector) : ℍ :=
  (fderiv ℝ (fun x : Vector=>quaternion (expChart x)) (B l) a)*quaternion (R.retained l)
def secondQuaternion (R : Chart) (B : Output R) (l : Link 4 R.n) (a b : Vector) : ℍ :=
  (fderiv ℝ (fderiv ℝ (fun x : Vector=>quaternion (expChart x))) (B l) a b)*
    quaternion (R.retained l)

lemma firstQuaternion_norm (R : Chart) (B : Output R) (l : Link 4 R.n) (a : Vector) :
    ‖firstQuaternion R B l a‖≤‖a‖ := by
  rw [firstQuaternion,norm_mul,norm_quaternion,mul_one]
  exact expChart_first_norm _ _

lemma secondQuaternion_norm (R : Chart) (B : Output R) (l : Link 4 R.n)
    (hB : ‖B l‖≤1) (a b : Vector) : ‖secondQuaternion R B l a b‖≤3*‖a‖*‖b‖ := by
  rw [secondQuaternion,norm_mul,norm_quaternion,mul_one]
  have h:=(iteratedFDeriv ℝ 2 (fun x : Vector=>quaternion (expChart x)) (B l)).le_opNorm ![a,b]
  simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Fin.prod_univ_two] at h
  have he:=(norm_iteratedFDeriv_quaternion_expChart_le (B l) 2).trans
    ((Real.exp_le_exp.mpr hB).trans Real.exp_one_lt_three.le)
  exact h.trans ((mul_le_mul_of_nonneg_right he (by positivity)).trans_eq (by ring))

lemma parameter_first (R : Chart) (B A : Output R) (X : Noise R) :
    fderiv ℝ (chartHamiltonian R R.retained) (B,X) (A,0)=
      -(R.α*R.β)*∑l,meanFunction R l (firstQuaternion R B l (A l)) X := by
  let K:=chartHamiltonian R R.retained
  let Y:=freezeCoordinates R.region R.exterior X
  have hq (l : Link 4 R.n) : HasDerivAt
      (fun t : ℝ=>quaternion (expChart (B l+t • A l))*quaternion (R.retained l))
      (firstQuaternion R B l (A l)) 0 := by
    have hl : HasDerivAt (fun t : ℝ=>B l+t • A l) (A l) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const (A l)).const_add (B l)
    have he : HasFDerivAt (fun x : Vector=>quaternion (expChart x))
        (fderiv ℝ (fun x : Vector=>quaternion (expChart x)) (B l))
        ((fun t : ℝ=>B l+t • A l) 0) := by
      simpa only [zero_smul,add_zero] using
        (contDiff_quaternion_expChart.differentiable (by simp) (B l)).hasFDerivAt
    exact (he.comp_hasDerivAt 0 hl).mul_const (quaternion (R.retained l))
  have hd (l : Link 4 R.n) : HasDerivAt
      (fun t : ℝ=>⟪quaternion (R.retained l)-
        quaternion (expChart (B l+t • A l))*quaternion (R.retained l),mean (rootedChart R.n R.retained Y) l⟫_ℝ)
      (-meanFunction R l (firstQuaternion R B l (A l)) X) 0 := by
    convert! ((hasDerivAt_const (0:ℝ) (quaternion (R.retained l))).sub (hq l)).inner ℝ
      (hasDerivAt_const (0:ℝ) (mean (rootedChart R.n R.retained Y) l)) using 1
    simp only [inner_zero_right,zero_sub,inner_neg_left,zero_add,
      WilsonPosteriorSpatial.meanFunction,meanPair,Y]
  have hh:=((HasDerivAt.sum (u:=Finset.univ) (fun l _=>hd l)).const_mul (R.α*R.β)).const_add ((oneProfile R).hamiltonian X)
  simp only [Finset.sum_apply] at hh
  have he : (fun t : ℝ=>K ((B,X)+t • (A,0)))=
      fun t=>(oneProfile R).hamiltonian X+(R.α*R.β)*∑l,
        ⟪quaternion (R.retained l)-quaternion (expChart (B l+t • A l))*quaternion (R.retained l),
          mean (rootedChart R.n R.retained Y) l⟫_ℝ := by
    funext t
    simp only [K,chartHamiltonian,posteriorHamiltonian,outputShift,meanPair,
      Prod.smul_mk,Prod.mk_add_mk,smul_zero,add_zero,Pi.add_apply,Pi.smul_apply,quaternion_mul,Y]
  have hr:=deriv_ray ((chartHamiltonian_smooth R R.retained).differentiable (by norm_num)) (B,X) (A,0) 0
  rw [he,hh.deriv] at hr
  simp only [zero_smul,add_zero,Finset.sum_neg_distrib,mul_neg] at hr
  simpa only [neg_mul] using hr.symm

lemma parameter_first_single (R : Chart) (B : Output R) (X : Noise R)
    (l : Link 4 R.n) (a : Vector) :
    fderiv ℝ (chartHamiltonian R R.retained) (B,X) (Pi.single l a,0)=
      -(R.α*R.β)*meanFunction R l (firstQuaternion R B l a) X := by
  rw [parameter_first]
  congr 1
  rw [Finset.sum_eq_single l]
  · simp
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk,firstQuaternion,meanFunction,meanPair]
  · simp

lemma firstQuaternion_hasDeriv (R : Chart) (B A : Output R)
    (l : Link 4 R.n) (b : Vector) :
    HasDerivAt (fun t : ℝ=>firstQuaternion R (B+t • A) l b)
      (secondQuaternion R B l (A l) b) 0 := by
  have hl : HasDerivAt (fun t : ℝ=>B l+t • A l) (A l) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const (A l)).const_add (B l)
  have he : HasFDerivAt (fderiv ℝ (fun x : Vector=>quaternion (expChart x)))
      (fderiv ℝ (fderiv ℝ (fun x : Vector=>quaternion (expChart x))) (B l))
      ((fun t : ℝ=>B l+t • A l) 0) := by
    simpa only [zero_smul,add_zero] using
      ((contDiff_quaternion_expChart.fderiv_right (m:=1) (by norm_num)).differentiable
        (by norm_num) (B l)).hasFDerivAt
  have h:=((he.comp_hasDerivAt 0 hl).clm_apply (hasDerivAt_const (0:ℝ) b)).mul_const
    (quaternion (R.retained l))
  convert! h using 1
  simp only [secondQuaternion,Function.comp_def,map_zero,add_zero]

lemma parameter_second (R : Chart) (B A C : Output R) (X : Noise R) :
    fderiv ℝ (fderiv ℝ (chartHamiltonian R R.retained)) (B,X) (A,0) (C,0)=
      -(R.α*R.β)*∑l,meanFunction R l (secondQuaternion R B l (A l) (C l)) X := by
  let K:=chartHamiltonian R R.retained
  have hd (l : Link 4 R.n) : HasDerivAt
      (fun t : ℝ=>meanFunction R l (firstQuaternion R (B+t • A) l (C l)) X)
      (meanFunction R l (secondQuaternion R B l (A l) (C l)) X) 0 := by
    have h:=(firstQuaternion_hasDeriv R B A l (C l)).inner ℝ
      (hasDerivAt_const (0:ℝ) (mean (rootedChart R.n R.retained
        (freezeCoordinates R.region R.exterior X)) l))
    simpa only [meanFunction,meanPair,inner_zero_right,add_zero,zero_add] using h
  have hh:=(HasDerivAt.sum (u:=Finset.univ) (fun l _=>hd l)).const_mul (-(R.α*R.β))
  have hl : HasDerivAt (fun t : ℝ=>(B,X)+t • (A,0)) (A,0) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const (A,(0:Noise R))).const_add (B,X)
  have he : HasFDerivAt (fderiv ℝ K) (fderiv ℝ (fderiv ℝ K) (B,X))
      ((fun t : ℝ=>(B,X)+t • (A,0)) 0) := by
    simpa only [zero_smul,add_zero] using
      (((chartHamiltonian_smooth R R.retained).fderiv_right (m:=1) (by norm_num)).differentiable
        (by norm_num) (B,X)).hasFDerivAt
  have hh':=(he.comp_hasDerivAt 0 hl).clm_apply (hasDerivAt_const (0:ℝ) (C,(0:Noise R)))
  have hf : (fun t : ℝ=>fderiv ℝ K ((B,X)+t • (A,0)) (C,0))=
      fun t=>-(R.α*R.β)*∑l,meanFunction R l (firstQuaternion R (B+t • A) l (C l)) X := by
    funext t
    simp only [Prod.smul_mk,Prod.mk_add_mk,smul_zero,add_zero,K]
    exact parameter_first R (B+t • A) C X
  simp only [Function.comp_def,map_zero,add_zero] at hh'
  simp only [Finset.sum_apply] at hh
  rw [hf] at hh'
  simpa only [map_zero,add_zero] using hh'.unique hh

lemma parameter_second_single (R : Chart) (B : Output R) (X : Noise R)
    (l k : Link 4 R.n) (a b : Vector) :
    fderiv ℝ (fderiv ℝ (chartHamiltonian R R.retained)) (B,X)
      (Pi.single l a,0) (Pi.single k b,0)=
      if l=k then -(R.α*R.β)*meanFunction R l (secondQuaternion R B l a b) X else 0 := by
  rw [parameter_second]
  have he : (∑i,meanFunction R i
      (secondQuaternion R B i ((Pi.single l a : Output R) i) ((Pi.single k b : Output R) i)) X)=
      meanFunction R l (secondQuaternion R B l a ((Pi.single k b : Output R) l)) X := by
    rw [Finset.sum_eq_single l]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi,secondQuaternion,meanFunction,meanPair]
    · simp
  rw [he]
  split_ifs with h
  · subst k;simp
  · simp [Pi.single_eq_of_ne h,secondQuaternion,meanFunction,meanPair]

/-- The exact negative logarithm of the normalized output ratio. -/
def potential (R : Chart) : Output R→ℝ :=
  WilsonCycleResponse.pullback (fun U=>-Real.log (outputRatio R U)) R.retained

def entry (R : Chart) (B : Output R) (l k : Link 4 R.n) (a b : Vector) : ℝ :=
  fderiv ℝ (fderiv ℝ (potential R)) B (Pi.single l a) (Pi.single k b)

lemma potential_partition (R : Chart) : potential R=fun B=>
    -Real.log (∫X in Metric.closedBall (0:Noise R) R.r,
      Real.exp (-chartHamiltonian R R.retained (B,X)))+
    Real.log (∫X in Metric.closedBall (0:Noise R) R.r,Real.exp (-(oneProfile R).hamiltonian X)) := by
  funext B
  have hz := closedBall_partition_pos (fun X=>chartHamiltonian R R.retained (B,X))
    ((chartHamiltonian_smooth R R.retained).continuous.comp (continuous_const.prodMk continuous_id))
    R.radius_pos
  have hz0 := closedBall_partition_pos _ (oneProfile R).smooth.continuous R.radius_pos
  rw [potential,WilsonCycleResponse.pullback,outputRatio_posterior_partition,
    ←volume_restrict_closedBall_eq_ball (0:Noise R) R.radius_pos.ne']
  change -Real.log ((∫X in Metric.closedBall (0:Noise R) R.r,
    Real.exp (-chartHamiltonian R R.retained (B,X)))/
    (∫X in Metric.closedBall (0:Noise R) R.r,Real.exp (-(oneProfile R).hamiltonian X)))=_
  rw [Real.log_div hz.ne' hz0.ne']
  ring

lemma entry_identity (R : Chart) (B : Output R) (l k : Link 4 R.n) (a b : Vector) :
    entry R B l k a b=
      (if l=k then ∫X,-(R.α*R.β)*meanFunction R l (secondQuaternion R B l a b) X
        ∂posteriorLaw R (chartField R B) else 0)-
      covariance (fun X=>(R.α*R.β)*meanFunction R l (firstQuaternion R B l a) X)
        (fun X=>(R.α*R.β)*meanFunction R k (firstQuaternion R B k b) X)
        (posteriorLaw R (chartField R B)) := by
  have hz (B : Output R) := closedBall_partition_pos (fun X=>chartHamiltonian R R.retained (B,X))
    ((chartHamiltonian_smooth R R.retained).continuous.comp (continuous_const.prodMk continuous_id))
    R.radius_pos
  have h:=covariance_score_eq_hessian_sub_marginal (chartHamiltonian R R.retained)
    (chartHamiltonian_smooth R R.retained) (isCompact_closedBall (0:Noise R) R.r)
    hz B (Pi.single l a) (Pi.single k b)
  have hm : ((volume.restrict (Metric.closedBall (0:Noise R) R.r)).tilted
      (fun X=>-chartHamiltonian R R.retained (B,X)))=posteriorLaw R (chartField R B) := by
    rw [volume_restrict_closedBall_eq_ball (0:Noise R) R.radius_pos.ne']
    rfl
  rw [hm] at h
  simp_rw [parameter_first_single,parameter_second_single,neg_mul] at h
  rw [covariance_fun_neg_left,covariance_fun_neg_right,neg_neg] at h
  have he : entry R B l k a b=
      fderiv ℝ (fderiv ℝ (fun B : Output R=>-Real.log
        (∫X in Metric.closedBall (0:Noise R) R.r,Real.exp (-chartHamiltonian R R.retained (B,X)))))
        B (Pi.single l a) (Pi.single k b) := by
    have hf : fderiv ℝ (potential R)=fderiv ℝ (fun B : Output R=>-Real.log
        (∫X in Metric.closedBall (0:Noise R) R.r,Real.exp (-chartHamiltonian R R.retained (B,X)))) := by
      funext C
      rw [potential_partition]
      exact fderiv_add_const _
    rw [entry,hf]
  rw [he]
  split_ifs with hne
  · subst k
    simp only [ite_true,neg_mul] at h ⊢
    linarith only [h]
  · simp only [hne,ite_false,integral_zero] at h
    linarith only [h]

lemma meanFunction_abs (R : Chart) (l : Link 4 R.n) (q : ℍ) (X : Noise R) :
    |meanFunction R l q X|≤‖q‖ :=
  (abs_real_inner_le_norm _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (norm_mean_le _ _))

lemma scaled_covariance_posterior (R : Chart) (W : Field R.n)
    (l k : Link 4 R.n) (q z : ℍ) :
    covariance (fun X=>(R.α*R.β)*meanFunction R l q X)
      (fun X=>(R.α*R.β)*meanFunction R k z X) (posteriorLaw R W)=
    covariance (WilsonPosteriorSpatial.scaledMeanMark R l q)
      (WilsonPosteriorSpatial.scaledMeanMark R k z) (WilsonPosteriorSpatial.system R W).law := by
  have hmp:=WilsonPosteriorSpatial.measurePreserving R W
  rw [←hmp.map_eq]
  exact covariance_map_fun
    (((WilsonPosteriorSpatial.meanFunction_smooth R l q).continuous.const_mul
      (R.α*R.β)).aestronglyMeasurable)
    (((WilsonPosteriorSpatial.meanFunction_smooth R k z).continuous.const_mul
      (R.α*R.β)).aestronglyMeasurable) hmp.measurable.aemeasurable

lemma contact_bound (R : Chart) (B : Output R) (l : Link 4 R.n)
    (hB : ‖B l‖≤1) (a b : Vector) (ha : ‖a‖≤1) (hb : ‖b‖≤1) :
    |∫X,-(R.α*R.β)*meanFunction R l (secondQuaternion R B l a b) X
      ∂posteriorLaw R (chartField R B)|≤24*R.β := by
  have := posteriorLaw_probability R (chartField R B)
  have hβ : 0≤R.β:=by linarith [R.coupling]
  have hs : 0≤R.α*R.β:=mul_nonneg (by linarith [R.width_lower]) hβ
  have hq : ‖secondQuaternion R B l a b‖≤3 := by
    refine (secondQuaternion_norm R B l hB a b).trans ?_
    calc
      3*‖a‖*‖b‖≤3*1*1 := mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) hb
        (norm_nonneg _) (by norm_num)
      _=3 := by norm_num
  have hpoint (X : Noise R) : ‖-(R.α*R.β)*meanFunction R l (secondQuaternion R B l a b) X‖≤24*R.β := by
    rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg hs]
    have hh:=mul_le_mul_of_nonneg_left ((meanFunction_abs R l _ X).trans hq) hs
    have hw:=mul_le_mul_of_nonneg_right R.width_upper hβ
    nlinarith only [hh,hw]
  simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ:=posteriorLaw R (chartField R B)) (ae_of_all _ hpoint)

open WilsonConditionalCenter (centerGap centerGap_pos)

def rowBudget : ℝ := 24+(9216/centerGap*Real.exp (WilsonPosteriorSpatial.updateRate/2))*exponentialVolumeBound 4 WilsonPosteriorSpatial.spatialRate

/-- Mixed log-coordinate Hessian entries, including the diagonal contact. -/
theorem entry_decay (R : Chart) {δ : ℝ} (hδ : 0≤δ)
    (hsmall : δ≤centerGap/2304) (B : Output R)
    (hW : ∀l,‖quaternion (R.retained l)-quaternion (chartField R B l)‖≤δ)
    (hB : ∀l,‖B l‖≤1) (hr : 2*R.r≤1) (hb : ∀i∉R.region,‖R.exterior i‖≤1)
    (l k : Link 4 R.n) (a b : Vector) (ha : ‖a‖≤1) (hb' : ‖b‖≤1) :
    |entry R B l k a b|≤(if l=k then 24*R.β else 0)+
      (9216*R.β/centerGap*Real.exp (WilsonPosteriorSpatial.updateRate/2))*Real.exp (-(2*WilsonPosteriorSpatial.spatialRate)*dist l k) := by
  rw [entry_identity]
  have hn (x y : ℝ) : |x-y|≤|x|+|y| := by
    simpa only [Real.norm_eq_abs] using norm_sub_le x y
  apply (hn _ _).trans
  apply add_le_add
  · split_ifs
    · exact contact_bound R B l (hB l) a b ha hb'
    · simp
  · rw [scaled_covariance_posterior]
    exact WilsonPosteriorSpatial.scaled_covariance_decay R hδ hsmall (chartField R B) hW hr hb
      l k _ _ ((firstQuaternion_norm R B l a).trans ha) ((firstQuaternion_norm R B k b).trans hb')

/-- A volume-independent spatial row for the actual generated Hessian.
The bound includes equal and neighbouring links and arbitrary unit frames. -/
theorem hessian_weighted_row (R : Chart) {δ : ℝ} (hδ : 0≤δ)
    (hsmall : δ≤centerGap/2304) (B : Output R)
    (hW : ∀l,‖quaternion (R.retained l)-quaternion (chartField R B l)‖≤δ)
    (hB : ∀l,‖B l‖≤1) (hr : 2*R.r≤1) (hb : ∀i∉R.region,‖R.exterior i‖≤1)
    (a : Vector) (ha : ‖a‖≤1) (b : Link 4 R.n→Vector) (hb' : ∀k,‖b k‖≤1) (l : Link 4 R.n) :
    (∑k,Real.exp (WilsonPosteriorSpatial.spatialRate*dist l k)*|entry R B l k a (b k)|)≤R.β*rowBudget := by
  let C:=9216*R.β/centerGap*Real.exp (WilsonPosteriorSpatial.updateRate/2)
  have hc : 0≤C:=by dsimp only [C];positivity [centerGap_pos,R.coupling]
  have he (d : ℝ) : Real.exp (WilsonPosteriorSpatial.spatialRate*d)*(C*Real.exp (-(2*WilsonPosteriorSpatial.spatialRate)*d))=
      C*Real.exp (-WilsonPosteriorSpatial.spatialRate*d) := by
    rw [mul_left_comm,←Real.exp_add]
    congr 2
    ring
  have hd : (∑k : Link 4 R.n,Real.exp (WilsonPosteriorSpatial.spatialRate*dist l k)*(if l=k then 24*R.β else 0))=24*R.β := by
    rw [Finset.sum_eq_single l]
    · simp
    · intro k _ hk;simp [Ne.symm hk]
    · simp
  calc
    _≤∑k,Real.exp (WilsonPosteriorSpatial.spatialRate*dist l k)*((if l=k then 24*R.β else 0)+
        C*Real.exp (-(2*WilsonPosteriorSpatial.spatialRate)*dist l k)) := by
      apply Finset.sum_le_sum
      intro k _
      exact mul_le_mul_of_nonneg_left
        (entry_decay R hδ hsmall B hW hB hr hb l k a (b k) ha (hb' k)) (Real.exp_nonneg _)
    _=24*R.β+C*∑k,Real.exp (-WilsonPosteriorSpatial.spatialRate*dist l k) := by
      simp_rw [mul_add,he]
      rw [Finset.sum_add_distrib,hd,←mul_sum]
    _≤24*R.β+C*exponentialVolumeBound 4 WilsonPosteriorSpatial.spatialRate :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (sum_exp_dist_le (by decide : 0<4) WilsonPosteriorSpatial.spatialRate_pos l) hc)
    _=R.β*rowBudget := by dsimp only [rowBudget,C];ring

end Mettapedia.QuantumTheory.YangMills.WilsonOutputSpatial
