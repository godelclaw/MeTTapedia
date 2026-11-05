/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonFixedChartSchur
import Mettapedia.QuantumTheory.YangMills.WilsonCycleSecondResponse

/-!
# Logarithmic-coordinate contacts of the actual regular Wilson output

The input law, its domain, exterior and prior stay fixed. In the output
chart W_l=exp(B_l)*V0_l, the genuine Hessian of the negative log output
ratio is the ordered group Hessian in its instantaneous left velocity,
plus the first output score applied to the left acceleration. The exact
posterior, its centered score variance and every kernel normalizer stay
in this identity. The reference is not recentered when B varies.

The SU(2) exponential is globally 1-Lipschitz in chord distance, so the
velocity has no counting-mass increase. The left acceleration is at most
4*norm(B_l)*norm(A_l)^2 when norm(B_l)<=1. Its score pairs to zero with an
aligned path mean. These two cancellations give

  |accelerationContact| <= 32*beta*delta*(6*r+delta)*sum_l norm(A_l)^2

for input radius and exterior norm at most r<=1 and output log radius
at most delta<=1. In the thermal window r=delta=p/sqrt(beta), the bound
is 224*p^2 times the output counting mass, independent of beta and volume.

`logOutput_hessian_lower_thermal` combines this contact with the actual
fixed-input Schur comparison. For p>=0, epsilon>0, beta at least the existing
fixedChartThreshold(p,epsilon), and cutoff, twice the input radius, exterior
norm and output log radius at most p/sqrt(beta), it proves

  D2[-log outputRatio(exp(B)*V0)](A,A)
    >= Schur(V0,velocity) - (epsilon*beta+224*p^2)*sum_l norm(A_l)^2.

The frames represent the actual velocity and exist even at zero entries.
All inherited Chart hypotheses remain. The primitive integral agreement
also requires the original input radius and exterior at most cutoff/2.

This is the generated prior's coordinate Hessian. It does not include the
next averaged kernel or the next logarithmic Haar Jacobian. The Schur form
remains at V0; comparison with the current kinetic/winding form, conditional
chart assembly, local sourced normalizers and full-Haar bad interfaces
remain separate. Paying this coordinate contact alone does not establish
an additive coupling shift or repeated nonlinear integration.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open Finset MeasureTheory Set Filter
open scoped Classical Quaternion ContDiff Topology InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonLogChartContact
open SU2WilsonCoordinates SU2WilsonBlockPilot SU2WilsonAveragedRooted SU2WilsonAveragedBlock
open SU2WilsonAveragedSmallFieldHessian WilsonCycleResponse
open WilsonRegularCovariance WilsonRegularComparison WilsonRegularOutput WilsonRegularSchur
open WilsonFixedChartSchur StrongCouplingCrossing WilsonConditionalThird WilsonGeneratedFisher
open Mettapedia.ProbabilityTheory.LogConcave

lemma expChart_second_zero (A : Vector) :
    fderiv ℝ (fderiv ℝ (fun X : Vector=>quaternion (expChart X))) 0 A A=
      imaginary A*imaginary A := by
  have hd (t : ℝ) : HasDerivAt (fun u : ℝ=>quaternion (expChart (u • A)))
      (quaternion (expChart (t • A))*imaginary A) t := by
    simpa only [quaternion_expChart,map_smul] using hasDerivAt_exp_smul_const (imaginary A) t
  have he : deriv (fun t : ℝ=>quaternion (expChart (t • A)))=
      fun t : ℝ=>quaternion (expChart (t • A))*imaginary A := funext (fun t=>(hd t).deriv)
  have hh := ((hd 0).mul_const (imaginary A)).deriv
  rw [←he] at hh
  have hline := deriv2_ray (contDiff_quaternion_expChart.of_le (by norm_num)) 0 A 0
  simp only [zero_add,zero_smul,add_zero] at hline
  rw [hline] at hh
  simpa only [zero_smul,expChart_zero,quaternion_one,one_mul] using hh

lemma vector_imaginary_square (A : Vector) : vectorL (imaginary A*imaginary A)=0 := by
  ext i
  fin_cases i <;> simp [vectorL,imaginary,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul] <;> ring

def logAcceleration (B A : Vector) : Vector :=
  vectorL ((fderiv ℝ (fderiv ℝ (fun X : Vector=>quaternion (expChart X))) B A A)*
    star (quaternion (expChart B)))

lemma logAcceleration_bound {B : Vector} (hB : ‖B‖≤1) (A : Vector) :
    ‖logAcceleration B A‖≤4*‖B‖*‖A‖^2 := by
  let H (X : Vector) := fderiv ℝ (fderiv ℝ (fun Y : Vector=>quaternion (expChart Y))) X A A
  have hv := quaternion_expChart_jet_apply_variation hB A 2
  simp only [iteratedFDeriv_two_apply] at hv
  have hch : ‖star (quaternion (expChart B))-1‖≤‖B‖ := by
    have hh := expChart_chord_global B 0
    have he : star (quaternion (expChart B))-1=star (quaternion (expChart B)-1) := by rw [star_sub,star_one]
    rw [he,norm_star]
    simpa only [expChart_zero,quaternion_one,sub_zero] using hh
  have hnorm : ‖H 0‖=‖A‖^2 := by
    rw [show H 0=imaginary A*imaginary A from expChart_second_zero A,norm_mul,norm_imaginary]
    ring
  have hz : vectorL (H 0)=0 := by rw [show H 0=imaginary A*imaginary A from expChart_second_zero A,vector_imaginary_square]
  have hprod := norm_product_difference (H B) (star (quaternion (expChart B))) (H 0) 1
  simp only [norm_star,norm_quaternion,mul_one,hnorm] at hprod
  have hvec : logAcceleration B A=vectorCLM (H B*star (quaternion (expChart B))-H 0) := by
    simp only [vectorCLM_apply,map_sub,hz,sub_zero,logAcceleration,H]
  rw [hvec]
  have hh := (vectorCLM.le_opNorm (H B*star (quaternion (expChart B))-H 0)).trans
    ((mul_le_mul_of_nonneg_right norm_vectorCLM_le (norm_nonneg _)).trans_eq (one_mul _))
  exact (hh.trans hprod).trans (by nlinarith only [hv,mul_le_mul_of_nonneg_left hch (sq_nonneg ‖A‖)])

lemma imaginary_pair_zero (A : Vector) (v : SU2) :
    ⟪imaginary A*quaternion v,quaternion v⟫_ℝ=0 := by
  rw [Quaternion.inner_def,mul_assoc,Quaternion.self_mul_star]
  have hn : Quaternion.normSq (quaternion v)=1 := by
    rw [Quaternion.normSq_eq_norm_mul_self,norm_quaternion];norm_num
  rw [hn,Quaternion.coe_one,mul_one,imaginary_re]

lemma mean_pair_tangent_bound (n : ℕ) (V W : Field n) (l : Link 4 n)
    (A : Vector) (B : Tangent n) (hB : ‖B‖≤1) :
    |meanPair n V l (imaginary A*quaternion (W l)) B|≤
      ‖A‖*(6*‖B‖+‖quaternion (W l)-quaternion (V l)‖) := by
  let q := imaginary A*quaternion (W l)
  have hq : ‖q‖=‖A‖ := by simp only [q,norm_mul,norm_imaginary,norm_quaternion,mul_one]
  have hder : ∀X∈Metric.closedBall (0:Tangent n) 1,
      ‖fderiv ℝ (meanPair n V l q) X‖≤6*‖A‖ := by
    intro X hX
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro C
    exact (meanPair_first_norm_bound n V l q X C (fun i=>
      (norm_le_pi_norm X i).trans (by simpa using hX))).trans_eq (by rw [hq])
  have hh := (convex_closedBall (0:Tangent n) 1).norm_image_sub_le_of_norm_fderiv_le
    (fun X _=>(meanPair_smooth n V l q).differentiable (by simp) X) hder
    (by simp : (0:Tangent n)∈Metric.closedBall 0 1) (by simpa using hB : B∈Metric.closedBall 0 1)
  simp only [sub_zero,Real.norm_eq_abs] at hh
  have hb : |meanPair n V l q 0|≤‖A‖*‖quaternion (W l)-quaternion (V l)‖ := by
    rw [meanPair_zero]
    have he : ⟪q,quaternion (V l)⟫_ℝ=⟪q,quaternion (V l)-quaternion (W l)⟫_ℝ := by
      rw [inner_sub_right,imaginary_pair_zero,sub_zero]
    rw [he]
    exact (abs_real_inner_le_norm _ _).trans_eq (by rw [hq,norm_sub_rev])
  have he := (abs_add_le (meanPair n V l q B-meanPair n V l q 0) (meanPair n V l q 0))
  simp only [sub_add_cancel] at he
  exact (he.trans (add_le_add hh hb)).trans_eq (by ring)


def chartField (R : Chart) (B : Link 4 R.n→Vector) : Field R.n :=
  fun l=>expChart (B l)*R.retained l

lemma chartField_chord (R : Chart) (B : Link 4 R.n→Vector) (l : Link 4 R.n) :
    ‖quaternion (chartField R B l)-quaternion (R.retained l)‖≤‖B l‖ := by
  have hh := expChart_chord_global (B l) 0
  simpa only [chartField,quaternion_mul,←sub_one_mul,norm_mul,norm_quaternion,mul_one,
    expChart_zero,quaternion_one,sub_zero] using hh

def accelerationMark (R : Chart) (B A : Link 4 R.n→Vector) (X : Noise R) : ℝ :=
  -(R.α*R.β)*∑l,meanPair R.n R.retained l
    (imaginary (logAcceleration (B l) (A l))*quaternion (chartField R B l))
      (freezeCoordinates R.region R.exterior X)

lemma accelerationMark_continuous (R : Chart) (B A : Link 4 R.n→Vector) :
    Continuous (accelerationMark R B A) := by
  apply Continuous.const_mul
  exact continuous_finsetSum _ (fun l _=>
    (meanPair_smooth R.n R.retained l _).continuous.comp
      (contDiff_freezeCoordinates R.region R.exterior (k:=2)).continuous)

lemma accelerationMark_bound (R : Chart) {r δ : ℝ} (hr : 0≤r) (hr1 : r≤1)
    (hδ : 0≤δ) (hδ1 : δ≤1) (B A : Link 4 R.n→Vector) (hB : ∀l,‖B l‖≤δ)
    (X : Noise R) (hX : ‖X‖≤r) (hb : ∀i∉R.region,‖R.exterior i‖≤r) :
    |accelerationMark R B A X|≤32*R.β*δ*(6*r+δ)*(∑l,‖A l‖^2) := by
  have hx := norm_freezeCoordinates_le R.region R.exterior X hr hX hb
  have hs : 0≤R.α*R.β := mul_nonneg (by linarith [R.width_lower]) (by linarith [R.coupling])
  have hh (l : Link 4 R.n) : |meanPair R.n R.retained l
      (imaginary (logAcceleration (B l) (A l))*quaternion (chartField R B l))
        (freezeCoordinates R.region R.exterior X)|≤4*δ*(6*r+δ)*‖A l‖^2 := by
    have hp := mean_pair_tangent_bound R.n R.retained (chartField R B) l (logAcceleration (B l) (A l)) (freezeCoordinates R.region R.exterior X) (hx.trans hr1)
    have ha := (logAcceleration_bound ((hB l).trans hδ1) (A l)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB l) (by norm_num)) (sq_nonneg _))
    have hq := (chartField_chord R B l).trans (hB l)
    have hc := mul_le_mul ha (add_le_add (mul_le_mul_of_nonneg_left hx (by norm_num)) hq)
      (by positivity : 0≤6*‖freezeCoordinates R.region R.exterior X‖+
        ‖quaternion (chartField R B l)-quaternion (R.retained l)‖)
      (by positivity : 0≤4*δ*‖A l‖^2)
    exact (hp.trans hc).trans_eq (by ring)
  unfold accelerationMark
  rw [abs_mul,abs_neg,abs_of_nonneg hs]
  apply (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun l _=>hh l))) hs).trans
  rw [←mul_sum]
  have hα := mul_le_mul_of_nonneg_right R.width_upper
    (show 0≤4*R.β*δ*(6*r+δ)*(∑l,‖A l‖^2) by positivity [R.coupling])
  nlinarith only [hα]

def accelerationContact (R : Chart) (B A : Link 4 R.n→Vector) : ℝ :=
  ∫X,accelerationMark R B A X ∂posteriorLaw R (chartField R B)

lemma accelerationContact_bound (R : Chart) {r δ : ℝ} (hr : 0≤r) (hr1 : r≤1)
    (hδ : 0≤δ) (hδ1 : δ≤1) (hR : R.r≤r)
    (B A : Link 4 R.n→Vector) (hB : ∀l,‖B l‖≤δ)
    (hb : ∀i∉R.region,‖R.exterior i‖≤r) :
    |accelerationContact R B A|≤32*R.β*δ*(6*r+δ)*(∑l,‖A l‖^2) := by
  let μ := posteriorLaw R (chartField R B)
  let := posteriorLaw_probability R (chartField R B)
  have hi : Integrable (accelerationMark R B A) μ :=
    (memLp_tilted_ball R.r (fun X=>-posteriorHamiltonian R (chartField R B) X) _
      (accelerationMark_continuous R B A) 1).integrable (by simp)
  have hae : ∀ᵐX ∂μ,‖X‖≤r := by
    apply (tilted_absolutelyContinuous _ _).ae_le
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with X hX
    exact (show ‖X‖<R.r by simpa using hX).le.trans hR
  have hh := integral_mono_ae hi.norm (integrable_const
    (32*R.β*δ*(6*r+δ)*(∑l,‖A l‖^2))) (hae.mono (fun X hX=>by
      simpa only [Real.norm_eq_abs] using accelerationMark_bound R hr hr1 hδ hδ1 B A hB X hX hb))
  rw [integral_const,probReal_univ,smul_eq_mul,one_mul] at hh
  exact (norm_integral_le_integral_norm _).trans hh

lemma accelerationContact_thermal (R : Chart) {p : ℝ} (hp : 0≤p)
    (hsmall : p/Real.sqrt R.β≤1) (hR : R.r≤p/Real.sqrt R.β)
    (B A : Link 4 R.n→Vector) (hB : ∀l,‖B l‖≤p/Real.sqrt R.β)
    (hb : ∀i∉R.region,‖R.exterior i‖≤p/Real.sqrt R.β) :
    |accelerationContact R B A|≤224*p^2*(∑l,‖A l‖^2) := by
  have hβ : 0<R.β := by linarith [R.coupling]
  have hθ : 0≤p/Real.sqrt R.β := div_nonneg hp (Real.sqrt_nonneg _)
  have hh := accelerationContact_bound R hθ hsmall hθ hsmall hR B A hB hb
  have he : 32*R.β*(p/Real.sqrt R.β)*(6*(p/Real.sqrt R.β)+p/Real.sqrt R.β)=224*p^2 := by
    have hs := Real.sq_sqrt hβ.le
    have hp := (Real.sqrt_pos.mpr hβ).ne'
    field_simp
    nlinarith only [congrArg (fun x : ℝ=>224*p^2*x) hs]
  simpa only [he] using hh


lemma logAcceleration_eq_curve (B A : Vector) (U : SU2) :
    vectorL (deriv (deriv (fun t : ℝ=>quaternion (expChart (B+t • A)*U))) 0*
      quaternion ((expChart B*U)⁻¹))=logAcceleration B A := by
  have hc : ContDiff ℝ 2 (fun t : ℝ=>quaternion (expChart (B+t • A))) :=
    (contDiff_quaternion_expChart.of_le (by norm_num)).comp
      (contDiff_const.add (contDiff_id.smul contDiff_const))
  simp only [quaternion_mul]
  rw [deriv2_product hc contDiff_const]
  simp only [deriv_const',deriv_const,mul_zero,add_zero]
  rw [deriv2_ray (contDiff_quaternion_expChart.of_le (by norm_num)),zero_smul,add_zero,
    SU2WilsonAveragedLinearization.quaternion_inv_star,quaternion_mul,star_mul]
  have hn : quaternion U*star (quaternion U)=1 := by
    rw [Quaternion.self_mul_star,Quaternion.normSq_eq_norm_mul_self,norm_quaternion]
    norm_num
  rw [show ∀a b : ℍ,(a*quaternion U)*(star (quaternion U)*b)=a*b from
    fun a b=>by rw [←mul_assoc,mul_assoc a,hn,mul_one]]
  rfl

lemma outputRatio_posterior_partition (R : Chart) (W : Field R.n) :
    outputRatio R W=
      (∫X in Metric.ball (0:Noise R) R.r,Real.exp (-posteriorHamiltonian R W X))/
      (∫X in Metric.ball (0:Noise R) R.r,Real.exp (-(oneProfile R).hamiltonian X)) := by
  rw [outputRatio_integral]
  dsimp only [Profile.system,SU2WilsonSmallField.Spatial.FiniteRangeGibbs.Field] at *
  simp_rw [show ∀B : WilsonRegularOutput.Space R,
    productDensity (R.α*R.β) (centers R B) W/productDensity (R.α*R.β) (centers R B) R.retained=
      Real.exp (-outputShift R.n (R.α*R.β) R.retained W (coordinates R B)) from
        fun B=>productDensity_ratio R.n (R.α*R.β) R.retained W (coordinates R B)]
  rw [show (fun B : WilsonRegularOutput.Space R=>Real.exp
      (-outputShift R.n (R.α*R.β) R.retained W (coordinates R B)))=
      (fun X : Noise R=>Real.exp (-outputShift R.n (R.α*R.β) R.retained W
        (freezeCoordinates R.region R.exterior X))) ∘ closedBallPiInclusion R.r from rfl]
  have hmp := (oneProfile R).measurePreserving.integral_comp (measurableEmbedding_closedBallPiInclusion R.r)
    (fun X : Noise R=>Real.exp (-outputShift R.n (R.α*R.β) R.retained W
      (freezeCoordinates R.region R.exterior X)))
  dsimp only [Profile.system,SU2WilsonSmallField.Spatial.FiniteRangeGibbs.Field] at hmp ⊢
  refine hmp.trans ?_
  unfold Profile.law
  rw [integral_tilted_neg]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ (fun X=>by dsimp only;rw [←Real.exp_add];congr 1;simp only [posteriorHamiltonian];ring)

def chartHamiltonian (R : Chart) (W : Field R.n)
    (p : (Link 4 R.n→Vector)×Noise R) : ℝ :=
  posteriorHamiltonian R (fun l=>expChart (p.1 l)*W l) p.2

lemma chartHamiltonian_smooth (R : Chart) (W : Field R.n) :
    ContDiff ℝ 2 (chartHamiltonian R W) := by
  unfold chartHamiltonian posteriorHamiltonian outputShift meanPair
  simp only [quaternion_mul]
  apply ((oneProfile R).smooth.of_le (by norm_num)).comp contDiff_snd |>.add
  apply ContDiff.mul contDiff_const
  apply ContDiff.sum
  intro l _
  apply ContDiff.inner
  · exact contDiff_const.sub (((contDiff_quaternion_expChart.of_le (by norm_num)).comp
      (by fun_prop : ContDiff ℝ 2 (fun p : (Link 4 R.n→Vector)×Noise R=>p.1 l))).mul contDiff_const)
  · exact ((SU2WilsonAveragedRooted.contDiff_mean_rootedChart R.n R.retained l).of_le (by norm_num)).comp
      ((contDiff_freezeCoordinates R.region R.exterior).comp contDiff_snd)

lemma logOutput_smooth (R : Chart) (W : Field R.n) :
    ContDiff ℝ 2 (pullback (fun U=>-Real.log (outputRatio R U)) W) := by
  let Z (B : Link 4 R.n→Vector) :=
    ∫X in Metric.closedBall (0:Noise R) R.r,Real.exp (-chartHamiltonian R W (B,X))
  let Z0 := ∫X in Metric.closedBall (0:Noise R) R.r,Real.exp (-(oneProfile R).hamiltonian X)
  have hz (B : Link 4 R.n→Vector) : 0<Z B := closedBall_partition_pos _
    ((chartHamiltonian_smooth R W).continuous.comp (continuous_const.prodMk continuous_id)) R.radius_pos
  have hz0 : 0<Z0 := closedBall_partition_pos _ (oneProfile R).smooth.continuous R.radius_pos
  have he : pullback (fun U=>-Real.log (outputRatio R U)) W=
      fun B=>-Real.log (Z B)+Real.log Z0 := by
    funext B
    rw [pullback,outputRatio_posterior_partition,
      ←volume_restrict_closedBall_eq_ball (0:Noise R) R.radius_pos.ne']
    change -Real.log (Z B/Z0)=_
    rw [Real.log_div (hz B).ne' hz0.ne']
    ring
  rw [he]
  exact ((contDiff_two_integral_compact _ (chartHamiltonian_smooth R W).neg.exp
    (isCompact_closedBall _ _)).log (fun B=>(hz B).ne')).neg.add contDiff_const

open WilsonGeneratedFisher WilsonGeneratedCurvature WilsonKernelOutputResponse WilsonRegularKinetic

local instance contact_space_nonempty (R : Chart) : Nonempty (WilsonRegularOutput.Space R) :=
  ⟨fun _=>⟨0,by simpa only [Metric.mem_closedBall,dist_self] using R.radius_pos.le⟩⟩
local instance contact_probability (R : Chart) : IsProbabilityMeasure (oneProfile R).system.law :=
  (oneProfile R).system.probability

def tangentMark (R : Chart) (W : Field R.n) (A : Link 4 R.n→Vector) (X : Noise R) : ℝ :=
  -(R.α*R.β)*∑l,meanPair R.n R.retained l (imaginary (A l)*quaternion (W l))
    (freezeCoordinates R.region R.exterior X)

lemma output_score_integral (R : Chart) (W : Field R.n) (A : Link 4 R.n→Vector) :
    WilsonCycleResponse.score (fun U=>-Real.log (outputRatio R U)) W A=
      ∫X,tangentMark R W A X ∂posteriorLaw R W := by
  obtain ⟨a,ha⟩ := exists_outputTangent R A
  let c : Link 4 R.n→ℝ := fun l=>‖A l‖
  have he (t : ℝ) : WilsonCycleResponse.flow A t W=rotation a c t W := by
    funext l
    have hl := congrFun ha l
    simp only [outputTangent] at hl
    change expChart (t • A l)*W l=WilsonKernelOutputResponse.flow (a l) (c l*t)*W l
    rw [flow_eq_expChart]
    congr 2
    calc
      t • A l=t • (c l • frameVector (a l)) := congrArg (fun x : Vector=>t • x) hl.symm
      _=(c l*t) • frameVector (a l) := by rw [smul_smul,mul_comm]
  have h1 := WilsonCycleResponse.hasDerivAt_flow (fun U=>-Real.log (outputRatio R U)) A W 0
    (by simpa only [WilsonCycleResponse.flow_zero] using (logOutput_smooth R W).differentiable (by norm_num) 0)
  have h2 := (generatedScore_is_log_derivative (X:=WilsonRegularOutput.Space R)
    (oneProfile R).system.law (R.α*R.β) (centers R) (counterweight R) (counterweight_pos R) a c W).neg
  simp only [WilsonCycleResponse.flow_zero] at h1
  simp_rw [he] at h1
  have hEq := h1.unique h2
  rw [hEq]
  unfold generatedScore
  rw [project_displaced R W _ _ (completeScore_displaced R W a c),←integral_neg]
  apply integral_congr_ae
  exact ae_of_all _ (fun X=>by
    simp only [posteriorScore,tangentMark,neg_mul,mul_sum,sum_neg_distrib]
    congr 1
    apply sum_congr rfl
    intro l _
    have hl := congrFun ha l
    simp only [outputTangent] at hl
    rw [←hl,map_smul]
    simp only [imaginary_frameVector,smul_mul_assoc,meanPair,inner_smul_left,
      starRingEnd_apply,star_trivial,c])


lemma tangentMark_joint_smooth (R : Chart) (W : Field R.n) (A : Link 4 R.n→Vector) :
    ContDiff ℝ 2 (fun p : (Link 4 R.n→Vector)×Noise R=>
      tangentMark R (fun l=>expChart (p.1 l)*W l) A p.2) := by
  unfold tangentMark meanPair
  simp only [quaternion_mul]
  apply ContDiff.mul contDiff_const
  apply ContDiff.sum
  intro l _
  apply ContDiff.inner
  · exact contDiff_const.mul (((contDiff_quaternion_expChart.of_le (by norm_num)).comp
      (by fun_prop : ContDiff ℝ 2 (fun p : (Link 4 R.n→Vector)×Noise R=>p.1 l))).mul contDiff_const)
  · exact ((contDiff_mean_rootedChart R.n R.retained l).of_le (by norm_num)).comp
      ((contDiff_freezeCoordinates R.region R.exterior).comp contDiff_snd)

lemma output_score_smooth (R : Chart) (W : Field R.n) (A : Link 4 R.n→Vector) :
    ContDiff ℝ 2 (pullback (fun U=>WilsonCycleResponse.score
      (fun V=>-Real.log (outputRatio R V)) U A) W) := by
  unfold pullback
  simp_rw [output_score_integral]
  exact contDiff_two_integral_tilted_ball (chartHamiltonian R W)
    (fun p : (Link 4 R.n→Vector)×Noise R=>tangentMark R (fun l=>expChart (p.1 l)*W l) A p.2)
      (chartHamiltonian_smooth R W) (tangentMark_joint_smooth R W A) R.radius_pos

def chartCurve (R : Chart) (B A : Link 4 R.n→Vector) (t : ℝ) : Field R.n :=
  fun l=>expChart (B l+t • A l)*R.retained l

lemma chartCurve_smooth (R : Chart) (B A : Link 4 R.n→Vector) (l : Link 4 R.n) :
    ContDiff ℝ 2 (fun t=>quaternion (chartCurve R B A t l)) := by
  simp only [chartCurve,quaternion_mul]
  exact ((contDiff_quaternion_expChart.of_le (by norm_num)).comp
    (contDiff_const.add (contDiff_id.smul contDiff_const))).mul contDiff_const

lemma chartCurve_zero (R : Chart) (B A : Link 4 R.n→Vector) : chartCurve R B A 0=chartField R B := by
  funext l;simp only [chartCurve,zero_smul,add_zero,chartField]

lemma chartCurve_acceleration (R : Chart) (B A : Link 4 R.n→Vector) :
    WilsonCycleSecondResponse.acceleration (chartCurve R B A) 0=
      fun l=>logAcceleration (B l) (A l) := by
  funext l
  simp only [WilsonCycleSecondResponse.acceleration,chartCurve,zero_smul,add_zero]
  exact logAcceleration_eq_curve (B l) (A l) (R.retained l)

lemma logOutput_chart_hessian (R : Chart) (B A : Link 4 R.n→Vector) :
    fderiv ℝ (fderiv ℝ (pullback (fun U=>-Real.log (outputRatio R U)) R.retained)) B A A=
      WilsonCycleResponse.second (fun U=>-Real.log (outputRatio R U)) (chartField R B)
        (WilsonCycleSecondResponse.velocity (chartCurve R B A) 0)
        (WilsonCycleSecondResponse.velocity (chartCurve R B A) 0)+accelerationContact R B A := by
  have hh := WilsonCycleSecondResponse.hasDerivAt_deriv_groupCurve
    (fun U=>-Real.log (outputRatio R U)) (chartCurve R B A) (chartCurve_smooth R B A)
    (fun t=>(logOutput_smooth R _).differentiable (by norm_num) 0)
    (fun P=>(output_score_smooth R _ P).differentiable (by norm_num) 0)
  have he : (fun t : ℝ=>-Real.log (outputRatio R (chartCurve R B A t)))=
      fun t=>pullback (fun U=>-Real.log (outputRatio R U)) R.retained (B+t • A) := rfl
  rw [he] at hh
  have hr := deriv2_ray (logOutput_smooth R R.retained) B A 0
  simp only [zero_smul,add_zero] at hr
  rw [←hr,hh.deriv,chartCurve_zero,chartCurve_acceleration,output_score_integral]
  rfl

lemma output_second_eq_rotation (R : Chart) (W : Field R.n)
    (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ) :
    WilsonCycleResponse.second (fun U=>-Real.log (outputRatio R U)) W (outputTangent R a c) (outputTangent R a c)=
      deriv (deriv (fun t=>-Real.log (outputRatio R (rotation a c t W)))) 0 := by
  let A := outputTangent R a c
  have he (t : ℝ) : WilsonCycleResponse.flow A t W=rotation a c t W := by
    funext l
    simp only [WilsonCycleResponse.flow,A,outputTangent,rotation,flow_eq_expChart,smul_smul,mul_comm]
  have hd : deriv (fun t=>-Real.log (outputRatio R (rotation a c t W)))=
      fun t=>WilsonCycleResponse.score (fun U=>-Real.log (outputRatio R U)) (WilsonCycleResponse.flow A t W) A := by
    funext t
    have hh := WilsonCycleResponse.hasDerivAt_flow (fun U=>-Real.log (outputRatio R U)) A W t
      ((logOutput_smooth R _).differentiable (by norm_num) 0)
    simpa only [he] using hh.deriv
  rw [hd]
  have hh := WilsonCycleResponse.hasDerivAt_flow
    (fun U=>WilsonCycleResponse.score (fun V=>-Real.log (outputRatio R V)) U A) A W 0
    (by simpa only [WilsonCycleResponse.flow_zero] using
      (output_score_smooth R W A).differentiable (by norm_num) 0)
  simpa only [WilsonCycleResponse.flow_zero,WilsonCycleResponse.second,A] using hh.deriv.symm


lemma expChart_first_norm (B A : Vector) :
    ‖fderiv ℝ (fun X : Vector=>quaternion (expChart X)) B A‖≤‖A‖ := by
  have hl : LipschitzWith 1 (fun X : Vector=>quaternion (expChart X)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [dist_eq_norm,NNReal.coe_one,one_mul] using expChart_chord_global x y
  exact ((fderiv ℝ (fun X : Vector=>quaternion (expChart X)) B).le_opNorm A).trans
    ((mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hl) (norm_nonneg _)).trans_eq (one_mul _))

lemma chartCurve_velocity_bound (R : Chart) (B A : Link 4 R.n→Vector) (l : Link 4 R.n) :
    ‖WilsonCycleSecondResponse.velocity (chartCurve R B A) 0 l‖≤‖A l‖ := by
  unfold WilsonCycleSecondResponse.velocity
  apply (norm_vector_leftFrame _ _).trans
  have hc : Differentiable ℝ (fun t : ℝ=>quaternion (expChart (B l+t • A l))) :=
    (contDiff_quaternion_expChart.comp (contDiff_const.add (contDiff_id.smul contDiff_const))).differentiable (by simp)
  have he := ((hc 0).hasDerivAt.mul_const (quaternion (R.retained l))).deriv
  change ‖deriv (fun t : ℝ=>quaternion (expChart (B l+t • A l)*R.retained l)) 0‖≤_
  simp only [quaternion_mul]
  rw [he,deriv_ray (contDiff_quaternion_expChart.differentiable (by simp)),zero_smul,add_zero,
    norm_mul,norm_quaternion,mul_one]
  exact expChart_first_norm (B l) (A l)

lemma chartCurve_velocity_mass (R : Chart) (B A : Link 4 R.n→Vector) :
    (∑l,‖WilsonCycleSecondResponse.velocity (chartCurve R B A) 0 l‖^2)≤∑l,‖A l‖^2 := by
  apply sum_le_sum
  intro l _
  exact pow_le_pow_left₀ (norm_nonneg _) (chartCurve_velocity_bound R B A l) 2

/-- The complete logarithmic-coordinate Hessian keeps the reference Schur
form of its instantaneous velocity. The coordinate acceleration costs only
224*p^2, with no volume or beta factor. -/
theorem logOutput_hessian_lower_thermal {p ε : ℝ} (hp : 0≤p) (hε : 0<ε)
    (R : Chart) (hβ : fixedChartThreshold p ε≤R.β)
    (hcutoff : R.cutoff≤p/Real.sqrt R.β) (hradius : 2*R.r≤p/Real.sqrt R.β)
    (hb : ∀i∉R.region,‖R.exterior i‖≤p/Real.sqrt R.β)
    (B A : Link 4 R.n→Vector) (hB : ∀l,‖B l‖≤p/Real.sqrt R.β)
    (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ)
    (ha : outputTangent R a c=WilsonCycleSecondResponse.velocity (chartCurve R B A) 0) :
    schur R a c-(ε*R.β+224*p^2)*(∑l,‖A l‖^2)≤
      fderiv ℝ (fderiv ℝ (pullback (fun U=>-Real.log (outputRatio R U)) R.retained)) B A A := by
  have hW (l : Link 4 R.n) : ‖quaternion (R.retained l)-quaternion (chartField R B l)‖≤p/Real.sqrt R.β := by
    rw [norm_sub_rev]
    exact (chartField_chord R B l).trans (hB l)
  have hθ := (thermal_scale_le hp hε R hβ).trans (min_le_left _ _)
  have hc := accelerationContact_thermal R hp hθ
    (by linarith only [hradius,R.radius_pos]) B A hB hb
  have hh := output_curvature_lower_thermal hp hε R hβ hcutoff hradius hb (chartField R B) hW a c
  have hm : (∑l,c l^2)≤∑l,‖A l‖^2 := by
    rw [←outputTangent_mass,ha]
    exact chartCurve_velocity_mass R B A
  have hm' := mul_le_mul_of_nonneg_left hm (mul_nonneg hε.le (show 0≤R.β by linarith [R.coupling]))
  rw [logOutput_chart_hessian,←ha,output_second_eq_rotation]
  have hcl := (abs_le.mp hc).1
  nlinarith only [hh,hm',hcl]

end Mettapedia.QuantumTheory.YangMills.WilsonLogChartContact
