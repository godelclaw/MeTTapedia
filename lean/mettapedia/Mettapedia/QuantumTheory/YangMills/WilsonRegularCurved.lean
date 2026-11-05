/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonRegularCurrent
import Mettapedia.QuantumTheory.YangMills.WilsonFlatKineticBounds
import Mettapedia.QuantumTheory.YangMills.WilsonCurvedKinetic

/-!
# The actual regular Schur response at curved retained fields

The source of the complete regional quadratic form has a stationary lift m.
The conditional gap and the actual rooted block contraction give

  centerGap^2 * sum_i norm(m_i)^2 <= 64 * sum_l c_l^2.

The true joint second derivative retains the Wilson curvature contact,
the finite-parameter kernel normalizer and the Haar logarithmic Jacobian.
The last two contributions are nonnegative at the aligned reference.
Combining the lift bound with the local curved holonomy comparison gives

  2*beta * generatedQuadratic(n,0,4,V,B)
    - beta * (19968*theta/centerGap^2) * sum_l c_l^2
      <= schur,

where theta=p/sqrt(beta) and B is the output rotation tangent. Index zero
means one integration. The generated quadratic is the minimum of the
covariant curl and the actual rooted block-derivative row squares; it is
not here identified with the frozen nonlinear kinetic/winding reference.

For p>=0 and positive errors epsilon, delta, define
Kc(p)=19968*p/centerGap^2. Above the explicit thresholds
(Kc(p)/epsilon)^2 and (K(p)*V4(eta/4)/delta)^2, the actual regular
negative-log output response is at least 2*beta times that row minimum
minus (epsilon+delta)*beta times the output counting mass. The existing
Chart hypotheses and its other thermal floors remain in force. The
constants are independent of volume, region, exterior, retained field
and rotation frames. No global proximity to a flat field is assumed.
The full leading row coefficient is retained; no fixed fractional loss
is introduced by the local Gram comparison.

This is a fixed regular-chart output theorem. Exact primitive integral
identification retains the existing radius/exterior bounds at half the
cutoff. There is no unconditioned Haar reserve, chart-wide next-law
convexity or repeated-state preservation theorem here. The counting error
cannot be absorbed in massless forward directions solely from this bound.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
open Finset MeasureTheory Set Filter
open scoped Classical Quaternion ContDiff Topology InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonRegularCurved
open StrongCouplingCrossing SU2WilsonCoordinates SU2WilsonAveragedBlock
open SU2WilsonBlockPilot SU2WilsonAveragedRooted WilsonRegularCovariance
open WilsonRegularComparison WilsonRegularOutput WilsonRegularSchur
open WilsonGeneratedFisher WilsonKernelOutputResponse WilsonConditionalCenter WilsonFlatKineticElimination
open WilsonFlatKineticBounds SU2WilsonAveragedPaths WilsonFlatKineticComparison
open Mettapedia.ProbabilityTheory.LogConcave Mettapedia.Analysis
open WilsonDyadicGeometry WilsonBlockGauge WilsonRegularKinetic
open SU2WilsonAveragedClassical WilsonCurrentWard SU2WilsonAveragedLaplace
open SU2WilsonAveragedHaarQuadratic SU2WilsonAveragedFixedRoot
open SU2WilsonAveragedRootedHistory SU2WilsonAveragedHaarHistory
open SU2WilsonAveragedSmallFieldHessian SU2WilsonAveragedNormalizerHessian
open WilsonHaarSchurResponse (coarseRay classicalRay normalizerRay)

lemma meanPair_first_le_block (n : ℕ) (V : Field n) (l : Link 4 n)
    (q : ℍ) (hq : ‖q‖≤1) (X : Tangent n) :
    |fderiv ℝ (meanPair n V l q) 0 X|≤‖rootBlockL n V X l‖ := by
  have hd := ((contDiff_mean_rootedChart n V l).differentiable (by simp)).differentiableAt (x:=0)
  unfold meanPair
  rw [fderiv_inner_apply ℝ (differentiableAt_const q) hd]
  have h := (abs_real_inner_le_norm q ((fderiv ℝ (fun A : Tangent n=>mean (rootedChart n V A) l) 0) X)).trans
    (mul_le_mul_of_nonneg_right hq (norm_nonneg _))
  simpa only [fderiv_const_apply,_root_.zero_apply,inner_zero_left,add_zero,one_mul,rootBlockL,LinearMap.coe_mk,AddHom.coe_mk,norm_mul,norm_star,
    norm_quaternion,mul_one] using h

lemma source_sq_le (R : Chart) (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ)
    (X : Noise R) :
    (source R a c X)^2≤((R.α*R.β)^2/4)*(∑l,c l^2)*(∑i,‖X i‖^2) := by
  let g (l : Link 4 R.n) := fderiv ℝ (meanPair R.n R.retained l
    (generator (a l)*quaternion (R.retained l))) 0 (insertCoordinates R.region X)
  have hg : (∑l,g l^2)≤(1/4:ℝ)*(∑i,‖X i‖^2) := by
    calc
      _≤countingMass (rootBlockL R.n R.retained (insertCoordinates R.region X)) := by
        apply sum_le_sum
        intro l _
        have h := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr
          (meanPair_first_le_block R.n R.retained l (generator (a l)*quaternion (R.retained l)) (generator_norm (a l) (R.retained l)) (insertCoordinates R.region X))
        simpa only [sq_abs] using h
      _≤_ := by
        simpa only [SU2HaarLaplace.coordinateMass,sum_norm_sq_insertCoordinates] using
          rootBlockL_mass_le R.n R.retained (insertCoordinates R.region X)
  have hs : source R a c X=(R.α*R.β)*(∑l,c l*g l) := by
    simp only [source,_root_.sum_apply,_root_.smul_apply,ContinuousLinearMap.comp_apply,
      smul_eq_mul,mul_sum]
    apply sum_congr rfl
    intro l _
    dsimp [g]
    ring
  rw [hs,mul_pow]
  have hcs := sum_mul_sq_le_sq_mul_sq univ c g
  have hmul := mul_le_mul_of_nonneg_left hg (show 0≤∑l,c l^2 from sum_nonneg (fun _ _=>sq_nonneg _))
  have h := mul_le_mul_of_nonneg_left (hcs.trans hmul) (sq_nonneg (R.α*R.β))
  nlinarith only [h]


lemma lift_mass_bound (R : Chart) (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ) :
    centerGap^2*(∑i,‖lift R a c i‖^2)≤64*(∑l,c l^2) := by
  let m := lift R a c
  let M : ℝ := ∑i,‖m i‖^2
  let C : ℝ := ∑l,c l^2
  have hM0 : 0≤M := sum_nonneg (fun _ _=>sq_nonneg _)
  have hC : 0≤C := sum_nonneg (fun _ _=>sq_nonneg _)
  change centerGap^2*M≤64*C
  by_cases hz : M=0
  · rw [hz,mul_zero];positivity
  have hM : 0<M := lt_of_le_of_ne hM0 (Ne.symm hz)
  have hβ : 0<R.β := by linarith [R.coupling]
  have hl : (R.β*centerGap/2)*M≤hessian R m m := (zeroProfile R).lower 0 m
  have he : hessian R m m=source R a c m := by
    exact congrArg (fun L : Noise R→L[ℝ] ℝ=>L m) (lift_stationary R a c)
  have hh := hessian_nonneg R m
  have hs := (sq_le_sq₀ (show 0≤(R.β*centerGap/2)*M by positivity [centerGap_pos]) hh).mpr hl
  rw [he] at hs
  have hu := source_sq_le R a c m
  change (source R a c m)^2≤((R.α*R.β)^2/4)*C*M at hu
  have hp : 0<R.β^2*M := mul_pos (sq_pos_of_pos hβ) hM
  have hc : centerGap^2*M≤R.α^2*C := by
    apply (mul_le_mul_iff_left₀ hp).mp
    nlinarith only [hs,hu]
  have ha : R.α^2≤64 := by nlinarith [R.width_lower,R.width_upper]
  exact hc.trans (mul_le_mul_of_nonneg_right ha hC)


lemma lift_contact_bound (R : Chart) (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ) :
    |WilsonCurvedHistoryHessian.curvatureContact (fun t : ℝ=>rootedChart R.n R.retained
      (t • insertCoordinates R.region (lift R a c)))|≤
        (13824/centerGap^2)*(R.p/Real.sqrt R.β)*(∑l,c l^2) := by
  have hθ : 0≤R.p/Real.sqrt R.β := div_nonneg R.thermal_nonneg (Real.sqrt_nonneg _)
  have hc := WilsonCurvedHistoryHessian.rooted_contact_bound R.n R.retained
    (insertCoordinates R.region (lift R a c)) hθ R.curvature
  simp only [SU2HaarLaplace.coordinateMass,sum_norm_sq_insertCoordinates] at hc
  have hm : (∑i,‖lift R a c i‖^2)≤64*(∑l,c l^2)/centerGap^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos centerGap_pos)).mpr
    nlinarith only [lift_mass_bound R a c]
  calc
    _≤216*(R.p/Real.sqrt R.β)*(∑i,‖lift R a c i‖^2) := hc
    _≤216*(R.p/Real.sqrt R.β)*(64*(∑l,c l^2)/centerGap^2) :=
      mul_le_mul_of_nonneg_left hm (mul_nonneg (by norm_num) hθ)
    _=_ := by ring


lemma softJoint_second (n : ℕ) (V : Field n) (B : Link 4 n→Vector) (X : Tangent n) :
    deriv (deriv (fun t : ℝ=>softPenalty (coarseRay n V B t)
      (rootedChart n V (t • X)))) 0=
        countingMass ((fun l=>imaginary (B l))-rootBlockL n V X) := by
  have ha := aligned_coarse_change n 0 (fun _=>V) (coarseRay n V B)
    (fixedRay n 0 V X) (by rw [coarseRay,leftVariation_zero]) (aligned_fixedRay n 0 V X)
  have h := (historyPenalty_hessian_of_alignedCurve n 0 (coarseRay n V B)
    (fixedRay n 0 V X) (contDiff_leftVariation _ _) ha).deriv
  change deriv (deriv (fun t : ℝ=>softPenalty (coarseRay n V B t)
    (rootedChart n V (t • X)))) 0=softJetEnergy (coarseRay n V B) (fun t=>rootedChart n V (t • X)) at h
  rw [h]
  unfold softJetEnergy countingMass
  apply sum_congr rfl
  intro l _
  have hv := leftJet_leftVariation V (fun l=>imaginary (B l)) (fun _=>imaginary_re _) l
  simp only [leftJet,leftVariation_zero] at hv
  change deriv (fun t : ℝ=>quaternion (coarseRay n V B t l)) 0*star (quaternion (V l))=imaginary (B l) at hv
  have hn (q : ℍ) : ‖q*star (quaternion (V l))‖=‖q‖ := by
    rw [norm_mul,norm_star,norm_quaternion,mul_one]
  rw [←hn,sub_mul,hv,(WilsonRegularCurrent.meanRay_derivative n V X l).deriv]
  rfl

lemma classicalJoint_second (n : ℕ) (α : ℝ) (V : Field n)
    (B : Link 4 n→Vector) (X : Tangent n) :
    deriv (deriv (classicalRay n 0 α V B X)) 0=
      curvatureJet (fun t : ℝ=>rootedChart n V (t • X))+
      α*countingMass ((fun l=>imaginary (B l))-rootBlockL n V X)+
      WilsonCurvedHistoryHessian.curvatureContact (fun t : ℝ=>rootedChart n V (t • X)) := by
  have ha := aligned_coarse_change n 0 (fun _=>V) (coarseRay n V B)
    (fixedRay n 0 V X) (by rw [coarseRay,leftVariation_zero]) (aligned_fixedRay n 0 V X)
  have hsoft := contDiffAt_historyPenalty_of_alignedCurve n 0 (coarseRay n V B)
    (fixedRay n 0 V X) (contDiff_leftVariation _ _) ha
  change ContDiffAt ℝ 2 (fun t : ℝ=>softPenalty (coarseRay n V B t) (rootedChart n V (t • X))) 0 at hsoft
  have hact := contDiffAt_action (fun t : ℝ=>rootedChart n V (t • X))
    (fun e=>(contDiff_finest_fixedRay n 0 V X e).contDiffAt)
  change deriv (deriv (fun t : ℝ=>SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)
    (rootedChart n V (t • X))+α*softPenalty (coarseRay n V B t) (rootedChart n V (t • X)))) 0=_
  rw [deriv_deriv_add_of_contDiffAt hact (contDiffAt_const.mul hsoft),deriv2_const_mul,
    softJoint_second,WilsonCurvedHistoryHessian.wilson_second_gram_contact (fun t : ℝ=>rootedChart n V (t • X))
      (contDiff_finest_fixedRay n 0 V X)]
  unfold curvatureJet
  ring

lemma jointRay_second_curved (R : Chart) (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ)
    (X : Tangent R.n) :
    deriv (deriv (jointRay R a c X)) 0=
      R.β*(curvatureJet (fun t : ℝ=>rootedChart R.n R.retained (t • X))+
        R.α*countingMass ((fun l=>imaginary (outputTangent R a c l))-rootBlockL R.n R.retained X))+
      R.β*WilsonCurvedHistoryHessian.curvatureContact (fun t : ℝ=>rootedChart R.n R.retained (t • X))+
      WilsonCurvedHistoryHessian.normalizerContact R.n 0 (R.α*R.β) R.retained X+
      (2/3:ℝ)*SU2HaarLaplace.coordinateMass X := by
  have hc := WilsonHaarSchurResponse.classicalRay_regular R.n 0 R.α R.retained (outputTangent R a c) X
  have hn := WilsonHaarSchurResponse.normalizerRay_regular R.n 0 (R.α*R.β) R.retained X
  have hh : ContDiffAt ℝ 2 (fun t : ℝ=>∑i,haarPotential (t • X i)) 0 :=
    ContDiffAt.sum (fun i _=>contDiffAt_haarPotential_line (X i))
  have he := funext (jointRay_decomposition R a c X)
  rw [he]
  simp only [Pi.smul_apply]
  rw [deriv_deriv_add_of_contDiffAt ((contDiffAt_const.mul hc).add hn) hh,
    deriv_deriv_add_of_contDiffAt (contDiffAt_const.mul hc) hn,deriv2_const_mul,
    classicalJoint_second,selectedHaar_ray_second]
  change _=_+_+deriv (deriv (normalizerRay R.n 0 (R.α*R.β) R.retained X)) 0+(2/3:ℝ)*(∑i,‖X i‖^2)
  ring

/-- The true joint Hessian controls the covariant row model up to local curvature. -/
lemma jointRay_second_ge_half_rows (R : Chart) (a : Link 4 R.n→Frame)
    (c : Link 4 R.n→ℝ) (X : Tangent R.n) :
    (R.β/2)*‖rowL R.n 0 4 R.retained (outputTangent R a c,X)‖^2-
      R.β*(216*(R.p/Real.sqrt R.β)+48*(R.p/Real.sqrt R.β)^2)*
        SU2HaarLaplace.coordinateMass X≤deriv (deriv (jointRay R a c X)) 0 := by
  have hβ : 0≤R.β := by linarith [R.coupling]
  have hθ : 0≤R.p/Real.sqrt R.β := div_nonneg R.thermal_nonneg (Real.sqrt_nonneg _)
  have hr := mul_le_mul_of_nonneg_left
    (WilsonCurvedKinetic.half_row_le_joint_gram R.n R.width_lower R.retained
      (outputTangent R a c) X hθ R.curvature) hβ
  have hc := mul_le_mul_of_nonneg_left
    (abs_le.mp (WilsonCurvedHistoryHessian.rooted_contact_bound R.n R.retained X hθ R.curvature)).1 hβ
  have hn := WilsonCurvedHistoryHessian.normalizerContact_nonneg R.n 0
    (show 0≤R.α*R.β by positivity [R.width_lower]) R.retained X
  have hm : 0≤SU2HaarLaplace.coordinateMass X := sum_nonneg (fun _ _=>sq_nonneg _)
  rw [jointRay_second_curved]
  nlinarith only [hr,hc,hn,hm]

/-- The full covariant row coefficient survives; curvature is an additive debit. -/
lemma jointRay_second_ge_covariant_rows (R : Chart) (a : Link 4 R.n→Frame)
    (c : Link 4 R.n→ℝ) (X : Tangent R.n) :
    R.β*‖rowL R.n 0 4 R.retained (outputTangent R a c,X)‖^2-
      312*R.β*(R.p/Real.sqrt R.β)*SU2HaarLaplace.coordinateMass X≤
        deriv (deriv (jointRay R a c X)) 0 := by
  have hβ : 0≤R.β := by linarith [R.coupling]
  have hθ : 0≤R.p/Real.sqrt R.β := div_nonneg R.thermal_nonneg (Real.sqrt_nonneg _)
  have hr := mul_le_mul_of_nonneg_left
    (WilsonCurvedKinetic.row_le_joint_gram R.n R.width_lower R.retained
      (outputTangent R a c) X hθ R.curvature) hβ
  have hc := mul_le_mul_of_nonneg_left
    (abs_le.mp (WilsonCurvedHistoryHessian.rooted_contact_bound R.n R.retained X hθ R.curvature)).1 hβ
  have hn := WilsonCurvedHistoryHessian.normalizerContact_nonneg R.n 0
    (show 0≤R.α*R.β by positivity [R.width_lower]) R.retained X
  have hm : 0≤SU2HaarLaplace.coordinateMass X := sum_nonneg (fun _ _=>sq_nonneg _)
  rw [jointRay_second_curved]
  nlinarith only [hr,hc,hn,hm]

/-- Counting-mass loss due to a curved retained field. -/
def curvatureDebit (θ : ℝ) : ℝ := 19968*θ/centerGap^2

lemma curvatureDebit_nonneg {θ : ℝ} (hθ : 0≤θ) : 0≤curvatureDebit θ := by
  unfold curvatureDebit
  positivity

/-- The regional Schur response dominates the covariant row minimum.  This does
not identify that minimum with the nonlinear kinetic and winding reference. -/
theorem schur_ge_covariant_rows (R : Chart) (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ) :
    2*R.β*generatedQuadratic R.n 0 4 R.retained (outputTangent R a c)-
      R.β*curvatureDebit (R.p/Real.sqrt R.β)*(∑l,c l^2)≤schur R a c := by
  let X := insertCoordinates R.region (lift R a c)
  have hβ : 0≤R.β := by linarith [R.coupling]
  have hθ : 0≤R.p/Real.sqrt R.β := div_nonneg R.thermal_nonneg (Real.sqrt_nonneg _)
  have hj := jointRay_second_ge_covariant_rows R a c X
  have hg := mul_le_mul_of_nonneg_left
    (generatedQuadratic_le_trial R.n 0 4 R.retained (outputTangent R a c) X) hβ
  have hm : SU2HaarLaplace.coordinateMass X≤64*(∑l,c l^2)/centerGap^2 := by
    simp only [X,SU2HaarLaplace.coordinateMass,sum_norm_sq_insertCoordinates]
    apply (le_div_iff₀ (sq_pos_of_pos centerGap_pos)).mpr
    nlinarith only [lift_mass_bound R a c]
  have hl := mul_le_mul_of_nonneg_left hm
    (show 0≤312*R.β*(R.p/Real.sqrt R.β) by positivity)
  have he : deriv (deriv (jointRay R a c X)) 0=schur R a c := by
    rw [jointRay_second,schur_cost_split]
    simp
  rw [he] at hj
  unfold curvatureDebit
  linear_combination hj + hg + hl

/-- Volume-independent coefficient for the curved thermal error. -/
def thermalCurvatureConstant (p : ℝ) : ℝ := curvatureDebit p

lemma thermalCurvatureConstant_nonneg {p : ℝ} (hp : 0≤p) :
    0≤thermalCurvatureConstant p := by
  exact curvatureDebit_nonneg hp

lemma curvatureDebit_thermal (R : Chart) :
    curvatureDebit (R.p/Real.sqrt R.β)≤thermalCurvatureConstant R.p/Real.sqrt R.β := by
  simp only [thermalCurvatureConstant,curvatureDebit]
  apply le_of_eq
  ring

lemma curvatureDebit_small (R : Chart) {ε : ℝ} (hε : 0<ε)
    (hβ : (thermalCurvatureConstant R.p/ε)^2≤R.β) :
    curvatureDebit (R.p/Real.sqrt R.β)≤ε := by
  have ht : 0<Real.sqrt R.β := Real.sqrt_pos.mpr (by linarith [R.coupling])
  have hs := Real.sqrt_le_sqrt hβ
  rw [Real.sqrt_sq (div_nonneg (thermalCurvatureConstant_nonneg R.thermal_nonneg) hε.le)] at hs
  exact (curvatureDebit_thermal R).trans ((div_le_iff₀ ht).mpr
    (by nlinarith only [(div_le_iff₀ hε).mp hs]))

/-- The actual regular output has a curved covariant-row lower bound, with two
separately adjustable volume-independent thermal errors. -/
theorem output_curvature_ge_covariant_rows (R : Chart)
    (hthermal : R.cutoff=R.p/Real.sqrt R.β) (hr1 : R.cutoff≤1)
    (hR : R.r≤R.cutoff) (hb : ∀i∉R.region,‖R.exterior i‖≤R.cutoff)
    {ε δ : ℝ} (hε : 0<ε) (hδ : 0<δ)
    (hβcurv : (thermalCurvatureConstant R.p/ε)^2≤R.β)
    (hβresponse : (thermalResponseConstant R.p*exponentialVolumeBound 4
      (WilsonRegularCovariance.spatialRate/4)/δ)^2≤R.β)
    (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ) :
    2*R.β*generatedQuadratic R.n 0 4 R.retained (outputTangent R a c)-
      (ε+δ)*R.β*(∑l,c l^2)≤
      deriv (deriv (fun t=>-Real.log (outputRatio R (rotation a c t R.retained)))) 0 := by
  have hs := schur_ge_covariant_rows R a c
  have he := mul_le_mul_of_nonneg_right (curvatureDebit_small R hε hβcurv)
    (show 0≤R.β*(∑l,c l^2) by positivity [R.coupling])
  have ho := output_curvature_ge_schur_thermal R hthermal hr1 hR hb hδ hβresponse a c
  nlinarith only [hs,he,ho]

/-- The curved lower bound holds for every tangent, including vanishing entries. -/
theorem output_curvature_ge_covariant_rows_tangent (R : Chart)
    (hthermal : R.cutoff=R.p/Real.sqrt R.β) (hr1 : R.cutoff≤1)
    (hR : R.r≤R.cutoff) (hb : ∀i∉R.region,‖R.exterior i‖≤R.cutoff)
    {ε δ : ℝ} (hε : 0<ε) (hδ : 0<δ)
    (hβcurv : (thermalCurvatureConstant R.p/ε)^2≤R.β)
    (hβresponse : (thermalResponseConstant R.p*exponentialVolumeBound 4
      (WilsonRegularCovariance.spatialRate/4)/δ)^2≤R.β)
    (B : Link 4 R.n→Vector) :
    2*R.β*generatedQuadratic R.n 0 4 R.retained B-
      (ε+δ)*R.β*(∑l,‖B l‖^2)≤
      deriv (deriv (fun t : ℝ=>-Real.log (outputRatio R
        (coarseRay R.n R.retained B t)))) 0 := by
  obtain ⟨a,ha⟩ := exists_outputTangent R B
  have hh := output_curvature_ge_covariant_rows R hthermal hr1 hR hb hε hδ
    hβcurv hβresponse a (fun l=>‖B l‖)
  simpa only [rotation_eq_coarseRay,ha] using hh

end Mettapedia.QuantumTheory.YangMills.WilsonRegularCurved
