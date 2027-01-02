/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonCurvatureTransport

/-!
# Conditional curvature sources from one unsourced gap

The fixed positive-reference source has an explicit kinetic constant
`gamma / (8 sourceCountingBudget)`, where gamma is the existing conditional
quadratic rate at relative kernel strength four. It is chosen before
coupling, volume, reference depth, retained background and selected anchors.
The unchanged source calibration spends at most gamma/64 of a counting
Hessian budget. Thus an unsourced conditional gap beta*gamma/4 suffices
for every required source tilt; an independent tilted-gap hypothesis is
unnecessary.

The source-moment estimate uses the original normalized compact chart law.
It keeps all twelve real source components per plaquette and the actual
nonzero curvature mean. Its normalization is the exact ratio of sourced
and unsourced restricted partition functions.

H is the supplied conditional potential. Applying the theorem to a current
Wilson state requires its exact action, kernel normalizer, Haar Jacobian
and generated interactions, together with the stated unsourced gap.
The current generated gap, comparison of the source mean with retained
minimum costs, and normalized bad-region reconstruction are not proved
by this conditional theorem. No forward counting-metric gap is assumed.
-/


set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Finset Set MeasureTheory
open scoped Classical Quaternion Topology ContDiff InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonConditionalCurvatureSource
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonCoordinates
open SU2WilsonBlockPilot SU2WilsonAveragedRooted SU2WilsonAveragedBlock
open WilsonConditionalReference WilsonKineticReference
open WilsonKineticResponse (sourceRate sourceRate_pos sourceRate_mul_upper energyUpper kernelBudget pairResponseBudget responseOrder)
open WilsonCurvatureTransport SU2WilsonAveragedStability SU2WilsonAveragedStiffness
open Mettapedia.ProbabilityTheory.LocalConvexity

attribute [local irreducible] localHistoryCoercivity in
private lemma frozen_hessian_decimal : sourceRate*referenceHessianBudget ≤ (1:ℝ)/1000000000 := by
  have hd := WilsonKineticCalibration.factorDecayRate_lower
  have hd0 := factorDecayRate_pos
  have hσ := sourceRate_pos.le
  have hCE : kernelBudget^2 ≤ energyUpper := by
    unfold energyUpper
    linarith only [wilsonReserve_pos]
  have hCW : wilsonReserve ≤ energyUpper := le_add_of_nonneg_right (sq_nonneg _)
  have hsk := (mul_le_mul_of_nonneg_left hCE hσ).trans sourceRate_mul_upper
  have hsw := (mul_le_mul_of_nonneg_left hCW hσ).trans sourceRate_mul_upper
  have he : Real.exp (factorDecayRate/4) ≤ 3 :=
    (Real.exp_le_exp.mpr (by linarith only [WilsonKineticCalibration.factorDecayRate_le_one])).trans Real.exp_one_lt_three.le
  have hinv : 1/factorDecayRate ≤ (10:ℝ)^38 := by
    apply (div_le_iff₀ hd0).mpr
    nlinarith only [hd]
  have hpoly : (32/factorDecayRate)^3 ≤ (32*(10:ℝ)^38)^3 :=
    pow_le_pow_left₀ (div_nonneg (by norm_num) hd0.le)
      (by simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hinv (by norm_num : (0:ℝ) ≤ 32)) 3
  have hpair : pairResponseBudget 3=12*Real.exp (factorDecayRate/4)*(32/factorDecayRate)^3*kernelBudget^2 := by
    unfold pairResponseBudget responseOrder kernelBudget
    norm_num only [Nat.factorial, Nat.cast_ofNat, Nat.cast_one]
    field_simp [hd0.ne']
    ring
  have hcoef : (54*12:ℝ)*Real.exp (factorDecayRate/4)*(32/factorDecayRate)^3 ≤
      (54*12:ℝ)*3*(32*(10:ℝ)^38)^3 := by
    exact mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num)) hpoly
      (by positivity) (by norm_num)
  have hh := mul_le_mul hcoef hsk (mul_nonneg hσ (sq_nonneg _)) (by norm_num)
  have hh' : sourceRate*(54*pairResponseBudget 3) ≤
      ((54*12:ℝ)*3*(32*(10:ℝ)^38)^3)*(localHistoryCoercivity 4/16) := by
    convert! hh using 1
    rw [hpair]
    ring
  have hw := mul_le_mul_of_nonneg_left hsw (by norm_num : (0:ℝ) ≤ 9648)
  have hK := mul_le_mul_of_nonneg_left WilsonKineticCalibration.localHistoryCoercivity_upper
    (by norm_num : (0:ℝ) ≤ (9648+(54*12:ℝ)*3*(32*(10:ℝ)^38)^3)/16)
  unfold referenceHessianBudget
  nlinarith only [hh',hw,hK]


/-- The unchanged source calibration spends less than one sixty-fourth of the conditional gap. -/
theorem frozen_source_hessian_allowance : sourceRate*referenceHessianBudget≤uniformConditionalRate 4/64:=by
  have hγ : (1:ℝ)/9438336≤uniformConditionalRate 4:=by
    rw [uniformConditionalRate_eq (by norm_num : (0:ℝ)<4)]
    norm_num only [show (4+32:ℝ)=36 by norm_num,show (65536+32/4:ℝ)=65544 by norm_num]
    apply (le_div_iff₀ (by positivity : (0:ℝ)<2359584*Real.pi^2)).mpr
    have hp:=pow_le_pow_left₀ Real.pi_pos.le Real.pi_le_four 2
    norm_num only [show (4:ℝ)^2=16 by norm_num] at hp
    nlinarith only [hp]
  linarith only [frozen_hessian_decimal,hγ]

/-- A fixed source-kinetic constant obtained from an unsourced conditional mass gap. -/
def conditionalSourceRate : ℝ:=uniformConditionalRate 4/(8*sourceCountingBudget)

lemma conditionalSourceRate_pos : 0<conditionalSourceRate:=
  div_pos (uniformConditionalRate_pos (by norm_num)) (by positivity [sourceCountingBudget_pos])

private lemma hessian_tilt (n j : ℕ) (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n)))
    (H : Tangent n→ℝ) (t : ℝ) (B A : Tangent n) (hH : ContDiffAt ℝ 2 H B) :
    fderiv ℝ (fderiv ℝ (fun X=>H X-t*referenceEnergy n j V T X)) B A A=
      fderiv ℝ (fderiv ℝ H) B A A-t*fderiv ℝ (fderiv ℝ (referenceEnergy n j V T)) B A A:=by
  have hF : ContDiffAt ℝ 2 (referenceEnergy n j V T) B:=
    ((contDiff_energy n j V T).of_le (by simp)).contDiffAt
  have heq : (fun X=>H X-t*referenceEnergy n j V T X)=H-(fun X=>t • referenceEnergy n j V T X):=rfl
  rw [heq]
  have hh:=iteratedFDeriv_sub_apply hH (hF.const_smul t)
  rw [iteratedFDeriv_const_smul_apply' (a:=t) hF] at hh
  have he:=congrArg (fun L : (Tangent n) [×2]→L[ℝ] ℝ=>L ![A,A]) hh
  simpa only [_root_.sub_apply,_root_.smul_apply,smul_eq_mul,iteratedFDeriv_two_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one] using he

/-- Every source tilt is paid from the unsourced gap; the actual action and Haar cost remain in H. -/
theorem frozen_tilted_kinetic {β t : ℝ} (hβ : 0<β) (ht0 : 0≤t) (ht : t≤sourceRate*β)
    (n j : ℕ) (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n)))
    (H : Tangent n→ℝ) (B A : Tangent n) (hH : ContDiffAt ℝ 2 H B)
    (hB : ∀i,‖B i‖≤1)
    (hgap : (β*uniformConditionalRate 4/4)*mass A≤fderiv ℝ (fderiv ℝ H) B A A) :
    (β*conditionalSourceRate)*‖fderiv ℝ (WilsonCurvatureSource.referenceCurvature n j V T) B A‖^2≤
      fderiv ℝ (fderiv ℝ (fun X=>H X-t*referenceEnergy n j V T X)) B A A := by
  have hm : 0≤mass A:=sum_nonneg (fun i (_ : i∈(univ : Finset (RootIndex n)))=>sq_nonneg ‖A i‖)
  have hE:=(abs_le.mp (reference_hessian_bound n j V T B A hB)).2
  have hEt:=mul_le_mul_of_nonneg_left hE ht0
  have htC:=mul_le_mul_of_nonneg_right ht referenceHessianBudget_pos.le
  have hC:=mul_le_mul_of_nonneg_left frozen_source_hessian_allowance hβ.le
  have hbound : t*referenceHessianBudget≤β*uniformConditionalRate 4/64:=by nlinarith only [htC,hC]
  have hbudget:=mul_le_mul_of_nonneg_right hbound hm
  have hsource:=mul_le_mul_of_nonneg_left (referenceCurvature_counting_bound n j V B A hB T)
    (mul_nonneg hβ.le conditionalSourceRate_pos.le)
  have hq : conditionalSourceRate*sourceCountingBudget=uniformConditionalRate 4/8:=by
    unfold conditionalSourceRate
    field_simp [sourceCountingBudget_pos.ne']
  have hsource' : (β*conditionalSourceRate)*‖fderiv ℝ (WilsonCurvatureSource.referenceCurvature n j V T) B A‖^2≤
      (β*uniformConditionalRate 4/8)*mass A:=by
    apply hsource.trans_eq
    calc
      _=β*(conditionalSourceRate*sourceCountingBudget)*mass A:=by ring
      _=_:=by rw [hq];ring
  change t*fderiv ℝ (fderiv ℝ (referenceEnergy n j V T)) B A A≤t*(referenceHessianBudget*mass A) at hEt
  rw [hessian_tilt n j V T H t B A hH]
  have hγm : 0≤uniformConditionalRate 4*mass A:=mul_nonneg (uniformConditionalRate_pos (by norm_num)).le hm
  have hβγm:=mul_nonneg hβ.le hγm
  nlinarith only [hgap,hEt,hbudget,hsource',hβγm]

/-- A fresh source moment at the supplied conditional potential; its nonzero mean cost is explicit. -/
theorem referenceEnergy_exp_moment_from_conditional_gap
    {β r R : ℝ} (hβ : 0<β) (hr : 0<r) (hr1 : 2*r≤1) (hrR : 2*r<R)
    (n j : ℕ) (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) (H : Tangent n→ℝ)
    (hH : ∀B,‖B‖<R→ContDiffAt ℝ 2 H B)
    (hgap : ∀B,‖B‖≤2*r→∀A,(β*uniformConditionalRate 4/4)*mass A≤fderiv ℝ (fderiv ℝ H) B A A) :
    (∫B,Real.exp (sourceRate*β*referenceEnergy n j V T B)
      ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun B=>-H B)))≤
      Real.exp (sourceRate*Real.exp (2*sourceRate/conditionalSourceRate)*
        ((6/conditionalSourceRate)*(T.card:ℝ)+(β/2)*
          ‖∫B,WilsonCurvatureSource.referenceCurvature n j V T B
            ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun B=>-H B))‖^2)):=by
  apply WilsonCurvatureSource.referenceEnergy_exp_moment_rank_mean hβ conditionalSourceRate_pos sourceRate_pos.le hr hrR n j V T H hH
  intro t ht B hB A
  exact frozen_tilted_kinetic hβ ht.1 ht.2 n j V T H B A (hH B (hB.trans_lt hrR))
    (fun i=>((norm_le_pi_norm B i).trans hB).trans hr1) (hgap B hB A)

/-- Source normalization is the ratio of the actual two restricted partition functions. -/
lemma referenceEnergy_exp_moment_eq_partition_ratio (n j : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (H : Tangent n→ℝ) (r t : ℝ) :
    (∫B,Real.exp (t*referenceEnergy n j V T B)
      ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun B=>-H B)))=
      (∫B in Metric.closedBall 0 r,Real.exp (-(H B-t*referenceEnergy n j V T B)))/
        (∫B in Metric.closedBall 0 r,Real.exp (-H B)):=by
  rw [Mettapedia.ProbabilityTheory.LogConcave.integral_tilted_neg]
  congr 1
  apply setIntegral_congr_fun measurableSet_closedBall
  intro B _
  change Real.exp (t*referenceEnergy n j V T B)*Real.exp (-H B)=
    Real.exp (-(H B-t*referenceEnergy n j V T B))
  rw [←Real.exp_add]
  congr 1
  ring

end Mettapedia.QuantumTheory.YangMills.WilsonConditionalCurvatureSource
