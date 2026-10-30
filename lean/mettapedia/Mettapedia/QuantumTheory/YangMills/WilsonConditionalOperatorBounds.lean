/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonConditionalCenter
import Mettapedia.QuantumTheory.YangMills.WilsonCurvatureTransport
import Mettapedia.QuantumTheory.YangMills.WilsonCovariantPrincipalBound

/-!
# Counting operator bounds for the constructed Wilson conditional reference

The differentiated nonlocal rows split exactly into covariant filters of
physical plaquette derivatives and connector contacts. The positive
complementary Gram bounds the first part without an absolute-kernel sum.
The connector derivative and second-action contacts remain explicit.

Write delta = theta*curvatureBudget + windingBudget*exp(-eta_g*L/8),
M = 1024+2*delta, and B3 = pairResponseBudget 3. The source derivative
squared is at most 2*M times the physical derivative mass, plus
432*B3*theta^2 times counting mass. The pair-energy Hessian is at most
(48*M+54*B3*theta+432*B3*theta^2) times counting mass.

The actual primitive Wilson, normalized-kernel and Haar-chart contributions
have absolute Hessian upper constant 2^23+64*exp(2) when beta >= 1,
0 <= alpha <= 8 and the coordinate radius is at most 1/66. Combining them
with the constructed reference gives upper constant
2^23+2^16+64*exp(2), and source derivative constant 2^16, under the explicit
curvature and winding thresholds. The thermal coupling floor and side
threshold are fixed before volume, reference depth, retained field, chart
point, direction or source anchors.

These are counting upper estimates for the explicitly constructed positive
reference, including its actual one-step normalized kernel and Haar cost.
They do not identify that reference with a current generated Hamiltonian.
The current kinetic/winding and remainder comparison, fixed-rate inverse,
unsourced current gap, source means and full bad-region payment remain
separate obligations.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Quaternion Topology ContDiff InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonConditionalOperatorBounds
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge WilsonMaxwellBlock
open SU2WilsonBlockPilot SU2WilsonBlockIntegration SU2WilsonCoordinates
open SU2WilsonAveragedBlock SU2WilsonAveragedPaths SU2WilsonAveragedClassical
open SU2WilsonAveragedKernel SU2WilsonAveragedCurvature SU2WilsonAveragedEntropy
open SU2WilsonAveragedRooted SU2WilsonAveragedHessian SU2WilsonAveragedNormalizerHessian
open SU2WilsonAveragedNormalizer SU2WilsonAveragedSmallFieldHessian
open SU2WilsonAveragedRootedHistory SU2WilsonAveragedHaarHistory SU2WilsonAveragedHaarQuadratic SU2WilsonAveragedFixedRoot
open SU2WilsonAveragedSmallFieldVariance SU2WilsonAveragedRegional WilsonConditionalKinetic

open WilsonConditionalCenter SU2WilsonAveragedResolvent SU2WilsonAveragedHaarFrames
open Mettapedia.ProbabilityTheory.LocalConvexity

def sharpHessianUpper : ℝ := 8388608+64*Real.exp 2

theorem logHamiltonian_second_bound_sharp (n : ℕ) {α β r : ℝ}
    (hα : 0 ≤ α) (hα8 : α ≤ 8) (hβ : 1 ≤ β)
    (hr : 0 ≤ r) (hrsmall : r ≤ 1 / 66) (V : Field n) (B A : Tangent n)
    (hB : ∀ i, ‖B i‖ ≤ r) :
    |deriv (deriv (fun t : ℝ => fixedLogHamiltonian n 0 β α V (B + t • A))) 0| ≤
      β * sharpHessianUpper * SU2HaarLaplace.coordinateMass A := by
  have hW := action_second_bound n V A
  have hP := softPenalty_second_bound n V A
  have hclass : |deriv (deriv (fun t : ℝ => fixedChartAction n 0 α V (t • A))) 0| ≤
      (216 + 2313 * α) * SU2HaarLaplace.coordinateMass A := by
    have he : (fun t : ℝ => fixedChartAction n 0 α V (t • A)) =
        (fun t => SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (rootedChart n V (t • A)) +
          α * softPenalty V (rootedChart n V (t • A))) := rfl
    have hc : ContDiffAt ℝ 2
        (fun B : Tangent n => softPenalty V (rootedChart n V B)) 0 :=
      (contDiffAt_penalty n 0 V 0 (wellCentered_fixedChart n 0 V 0
        (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1 / 66) (by simp))).of_le (by simp)
    have hs : ContDiffAt ℝ 2
        (fun t : ℝ => α * softPenalty V (rootedChart n V (t • A))) 0 := by
      have hh : ContDiffAt ℝ 2 (fun B : Tangent n => softPenalty V (rootedChart n V B))
          ((fun t : ℝ => t • A) 0) := by simpa only [zero_smul] using hc
      have hs0 : ContDiffAt ℝ 2 (fun t : ℝ => softPenalty V (rootedChart n V (t • A))) 0 :=
        ContDiffAt.comp (g := fun B : Tangent n => softPenalty V (rootedChart n V B))
          (f := fun t : ℝ => t • A) (0 : ℝ) hh (by fun_prop)
      exact contDiffAt_const.mul hs0
    have hw : ContDiffAt ℝ 2
        (fun t : ℝ => SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)
          (rootedChart n V (t • A))) 0 :=
      ((contDiff_action_rootedChart n V).of_le (by simp)).contDiffAt.comp 0 (by fun_prop)
    rw [he, deriv_deriv_add_of_contDiffAt hw hs]
    rw [deriv2_const_mul]
    have hαP : |α * deriv (deriv (fun t : ℝ => softPenalty V (rootedChart n V (t • A)))) 0| ≤
        α * (2313 * SU2HaarLaplace.coordinateMass A) := by
      rw [abs_mul, abs_of_nonneg hα]
      exact mul_le_mul_of_nonneg_left hP hα
    exact (abs_add_le _ _).trans ((add_le_add hW hαP).trans_eq (by ring))
  have hvar := fixedChartAction_hessian_variation hα n 0 V B A hr hrsmall hB
  have herr := fixedLogHamiltonian_second_error n 0
    (mul_nonneg hα (by linarith : 0 ≤ β)) V B A hr hrsmall hB
  have hmass : 0 ≤ SU2HaarLaplace.coordinateMass A := sum_nonneg (fun _ _ => sq_nonneg _)
  have hcur := (abs_le.mp hvar)
  have hcl := (abs_le.mp hclass)
  have htotal := (abs_le.mp herr)
  have hc : (216 + 2313 * α) + 16777216 * (1 + α) * r ≤ 4194304 := by
    have hp := mul_le_mul (show 1+α≤9 by linarith) hrsmall hr (show (0:ℝ)≤9 by norm_num)
    nlinarith only [hα8,hp]
  have hp := mul_le_mul_of_nonneg_right hc hmass
  have hcb : |deriv (deriv (fun t : ℝ => fixedChartAction n 0 α V (B + t • A))) 0| ≤
      4194304 * SU2HaarLaplace.coordinateMass A := by
    rw [abs_le]
    constructor <;> linarith only [hcur.1, hcur.2, hcl.1, hcl.2, hp]
  have hbabs : |β * deriv (deriv (fun t : ℝ => fixedChartAction n 0 α V (B + t • A))) 0| ≤
      β * (4194304 * SU2HaarLaplace.coordinateMass A) := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ β by linarith)]
    exact mul_le_mul_of_nonneg_left hcb (by linarith)
  have hbc := abs_le.mp hbabs
  have hd := mul_le_mul_of_nonneg_right hβ
    (mul_nonneg (show 0 ≤ 4194304 + 64 * Real.exp 2 by positivity) hmass)
  have hβmass : 0 ≤ β * SU2HaarLaplace.coordinateMass A := mul_nonneg (by linarith) hmass
  rw [abs_le]
  constructor <;> unfold sharpHessianUpper <;> nlinarith only [hbc.1, hbc.2,
    htotal.1, htotal.2, hd, hβmass]


lemma hamiltonian_hessian_upper_sharp (n : ℕ) {α β r : ℝ}
    (hα : 0≤α) (hα8 : α≤8) (hβ : 1≤β) (hr : 0≤r) (hrsmall : r≤1/66)
    (V : Field n) (B A : Tangent n) (hB : ∀ i,‖B i‖≤r) :
    |fderiv ℝ (fderiv ℝ (hamiltonian n β α V)) B A A|≤
      β*sharpHessianUpper*mass A := by
  have h := logHamiltonian_second_bound_sharp n hα hα8 hβ hr hrsmall V B A hB
  have he := deriv2_ray_at (contDiffAt_hamiltonian n β α V B hr hrsmall hB) A
  change |deriv (deriv (fun t : ℝ=>hamiltonian n β α V (B+t • A))) 0|≤_ at h
  rw [he] at h
  exact h

open WilsonCurvatureTransport WilsonCovariantCommutator WilsonCovariantFourierProduct
open WilsonKineticReference WilsonKineticLocality WilsonConditionalReference
open WilsonCovariantPrincipalBound WilsonCovariantEnergy

lemma transportedRow_eq_referenceFilter (n j : ℕ) (V : Link 4 n → SU2)
    (B A : Tangent n) (p : Plaquette 4 (doubleIndex n)) (b : Bool) :
    transportedRow n j V B A p b=
      referenceFilter j (rootedChart n V B) p.2.1.1 p.2.1.2 b
        (fun y => fderiv ℝ (physicalChord n V (y,p.2)) B A) p.1 := by
  symm
  have hp (z : Site 4 (doubleIndex n)) :
      referenceCoefficient (doubleIndex n) j p.2.1.1 p.2.1.2 b z •
        word (rootedChart n V B) (connectorWord 0 z)
          (fun y => fderiv ℝ (physicalChord n V (y,p.2)) B A) p.1=
      factorCoefficient n j p b (p.1+z) • transportedDerivative n V B A p.1 (p.1+z,p.2) := by
    have hw : connectorWord p.1 (p.1+z)=connectorWord 0 z := by
      simpa only [add_zero] using connectorWord_translate p.1 0 z
    have hk : factorKernel (doubleIndex n) j p.2.1.1 p.2.1.2 p.1 (p.1+z)=
        factorKernel (doubleIndex n) j p.2.1.1 p.2.1.2 0 z := by
      simpa only [add_zero] using factorKernel_translate (doubleIndex n) j p.2.1.1 p.2.1.2 p.1 0 z
    rw [←hw,connectorWord_apply]
    simp only [referenceCoefficient,factorCoefficient,hk,transportedDerivative,rootConnector]
  simp only [referenceFilter,WilsonCovariantCommutator.filter,Finset.sum_apply,Pi.smul_apply]
  simp_rw [hp]
  exact Equiv.sum_comp (Equiv.addLeft p.1) (fun y : Site 4 (doubleIndex n) =>
    factorCoefficient n j p b y • transportedDerivative n V B A p.1 (y,p.2))

lemma referenceFilter_gram_upper {n : ℕ} (j : ℕ) (U : Link 4 n → SU2) (μ ν : Fin 4)
    {θ : ℝ} (hθ : 0≤θ) (hreg : Regular U θ) (f : WilsonCovariantEnergy.Field n) :
    wilsonReserve*WilsonCovariantEnergy.energy f+
      (∑ x : Site 4 n,∑ b : Bool,‖referenceFilter j U μ ν b f x‖^2)≤
      (1024+2*WilsonCovariantPrincipalBound.defectBudget n θ)*WilsonCovariantEnergy.energy f := by
  have h := referenceGram_quadratic_upper j U μ ν θ hθ hreg f
  rw [pairing_add_right,pairing_smul_right,pairing_self,←kernelGram_reference,
    kernelGram_pairing,pairing_self,pairing_self] at h
  change wilsonReserve*WilsonCovariantEnergy.energy f+
    (WilsonCovariantEnergy.energy (referenceFilter j U μ ν false f)+
      WilsonCovariantEnergy.energy (referenceFilter j U μ ν true f))≤
    (1024+2*WilsonCovariantPrincipalBound.defectBudget n θ)*WilsonCovariantEnergy.energy f at h
  simpa only [Fintype.sum_bool,Finset.sum_add_distrib,
    WilsonCovariantEnergy.energy,add_comm,add_left_comm,add_assoc] using h

lemma transportedRows_gram_upper (n j : ℕ) (V : Link 4 n → SU2)
    (B A : Tangent n) {θ : ℝ} (hθ : 0≤θ)
    (hF : ∀ p : Plaquette 4 (doubleIndex n),‖physicalChord n V p B‖≤θ)
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    wilsonReserve*physicalDerivativeMass n V B A+
      (∑ p∈T,∑ b : Bool,‖transportedRow n j V B A p b‖^2)≤
      (1024+2*WilsonCovariantPrincipalBound.defectBudget (doubleIndex n) θ)*physicalDerivativeMass n V B A := by
  have hr : Regular (rootedChart n V B) θ := regular_of_plaquettes _ θ hθ hF
  have hpl (pl : Plane 4) := referenceFilter_gram_upper j (rootedChart n V B)
    pl.1.1 pl.1.2 hθ hr (fun y => fderiv ℝ (physicalChord n V (y,pl)) B A)
  have hall : wilsonReserve*physicalDerivativeMass n V B A+
      (∑ p : Plaquette 4 (doubleIndex n),∑ b : Bool,‖transportedRow n j V B A p b‖^2)≤
      (1024+2*WilsonCovariantPrincipalBound.defectBudget (doubleIndex n) θ)*physicalDerivativeMass n V B A := by
    have hm : physicalDerivativeMass n V B A=
        ∑ pl : Plane 4,WilsonCovariantEnergy.energy
          (fun y => fderiv ℝ (physicalChord n V (y,pl)) B A) := by
      unfold physicalDerivativeMass WilsonCovariantEnergy.energy
      rw [Fintype.sum_prod_type,Finset.sum_comm]
    have ht : (∑ p : Plaquette 4 (doubleIndex n),∑ b : Bool,‖transportedRow n j V B A p b‖^2)=
        ∑ pl : Plane 4,∑ x : Site 4 (doubleIndex n),∑ b : Bool,
          ‖referenceFilter j (rootedChart n V B) pl.1.1 pl.1.2 b
            (fun y => fderiv ℝ (physicalChord n V (y,pl)) B A) x‖^2 := by
      simp_rw [transportedRow_eq_referenceFilter]
      rw [Fintype.sum_prod_type,Finset.sum_comm]
    rw [hm,ht,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun pl _ => hpl pl)
  have hs : (∑ p∈T,∑ b : Bool,‖transportedRow n j V B A p b‖^2)≤
      ∑ p : Plaquette 4 (doubleIndex n),∑ b : Bool,‖transportedRow n j V B A p b‖^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun _ _ _ => sum_nonneg (fun _ _ => sq_nonneg _))
  linarith only [hall,hs]

lemma rows_gram_upper (n j : ℕ) (V : Link 4 n → SU2) (B A : Tangent n)
    (hB : ∀ i,‖B i‖≤1) {θ : ℝ} (hθ : 0≤θ)
    (hF : ∀ p : Plaquette 4 (doubleIndex n),‖physicalChord n V p B‖≤θ)
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    wilsonReserve*physicalDerivativeMass n V B A+
    (∑ p∈T,∑ b : Bool,
      ‖fderiv ℝ (fun X : Tangent n => row j (rootedChart n V X) p b) B A‖^2)≤
      2*(1024+2*WilsonCovariantPrincipalBound.defectBudget (doubleIndex n) θ)*
        physicalDerivativeMass n V B A+sourceMassBudget*θ^2*mass A := by
  have hp (p : Plaquette 4 (doubleIndex n)) (b : Bool) :
      ‖fderiv ℝ (fun X : Tangent n => row j (rootedChart n V X) p b) B A‖^2≤
        2*‖transportedRow n j V B A p b‖^2+2*‖contactRow n j V B A p b‖^2 := by
    rw [row_fderiv_split]
    have hh := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
      (norm_add_le (transportedRow n j V B A p b) (contactRow n j V B A p b))
    nlinarith only [hh,sq_nonneg (‖transportedRow n j V B A p b‖-‖contactRow n j V B A p b‖)]
  have hs := sum_le_sum (fun p (_ : p∈T) => sum_le_sum (fun b (_ : b∈(univ:Finset Bool)) => hp p b))
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at hs
  have ht := transportedRows_gram_upper n j V B A hθ hF T
  have hr : 0≤wilsonReserve*physicalDerivativeMass n V B A :=
    mul_nonneg wilsonReserve_pos.le (physicalDerivativeMass_nonneg n V B A)
  have hc0 := contactRow_gram_le n j V B A hB hθ hF T false
  have hc1 := contactRow_gram_le n j V B A hB hθ hF T true
  have hc : (∑ p∈T,∑ b : Bool,‖contactRow n j V B A p b‖^2)≤
      216*θ^2*WilsonKineticResponse.pairResponseBudget 3*mass A := by
    simp only [Fintype.sum_bool,Finset.sum_add_distrib]
    linarith only [hc0,hc1]
  unfold sourceMassBudget
  nlinarith only [hs,ht,hr,hc]

/-- The actual inserted three-row source retains every connector derivative. -/
theorem referenceCurvature_derivative_upper (n j : ℕ) (V : Link 4 n → SU2)
    (B A : Tangent n) (hB : ∀ i,‖B i‖≤1) {θ : ℝ} (hθ : 0≤θ)
    (hF : ∀ p : Plaquette 4 (doubleIndex n),‖physicalChord n V p B‖≤θ)
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    ‖fderiv ℝ (WilsonCurvatureSource.referenceCurvature n j V T) B A‖^2≤
      2*(1024+2*WilsonCovariantPrincipalBound.defectBudget (doubleIndex n) θ)*
        physicalDerivativeMass n V B A+sourceMassBudget*θ^2*mass A := by
  have hr := rows_gram_upper n j V B A hB hθ hF T
  have hn : (∑ p∈T,‖fderiv ℝ (sourceRow n j V p none) B A‖^2)≤
      wilsonReserve*physicalDerivativeMass n V B A := by
    simp_rw [sourceRow_none_fderiv_norm_sq]
    rw [←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun _ _ _ => sq_nonneg _)) wilsonReserve_pos.le
  rw [referenceCurvature_fderiv_norm_sq]
  simp only [Fintype.sum_option,Finset.sum_add_distrib]
  change (∑ p∈T,‖fderiv ℝ (sourceRow n j V p none) B A‖^2)+
      (∑ p∈T,∑ b : Bool,
        ‖fderiv ℝ (fun X : Tangent n => row j (rootedChart n V X) p b) B A‖^2)≤_
  linarith only [hr,hn]

lemma pairEnergy_second_upper (n j : ℕ) (V : Link 4 n → SU2) (B A : Tangent n)
    (hB : ∀ i,‖B i‖≤1) {θ : ℝ} (hθ : 0≤θ)
    (hF : ∀ p : Plaquette 4 (doubleIndex n),‖physicalChord n V p B‖≤θ)
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    deriv (deriv (fun t : ℝ => pairEnergy n j V T (B+t • A))) 0≤
      (48*(1024+2*WilsonCovariantPrincipalBound.defectBudget (doubleIndex n) θ)+
        WilsonConditionalReferenceCoercivity.pairContactBudget*θ+sourceMassBudget*θ^2)*mass A := by
  have he := WilsonConditionalReferenceCoercivity.pairEnergy_second_gram_error n j V B A hB hθ hF T
  rw [show SU2HaarLaplace.coordinateMass A=mass A from rfl] at he
  have hg := rows_gram_upper n j V B A hB hθ hF T
  have hm := physicalDerivativeMass_le n V B A
  have hM : 0≤2*(1024+2*WilsonCovariantPrincipalBound.defectBudget (doubleIndex n) θ) := by
    positivity [WilsonCovariantPrincipalBound.defectBudget_nonneg (doubleIndex n) hθ]
  have hb := mul_le_mul_of_nonneg_left hm hM
  have hn : 0≤wilsonReserve*physicalDerivativeMass n V B A :=
    mul_nonneg wilsonReserve_pos.le (physicalDerivativeMass_nonneg n V B A)
  unfold WilsonConditionalReferenceCoercivity.pairContactBudget
  have h := (abs_le.mp he).2
  nlinarith only [h,hg,hb,hn]

open WilsonConditionalReferenceCoercivity WilsonConditionalSources SU2WilsonAveragedLaplace

lemma positiveReferenceHamiltonian_eq_primitive (n j : ℕ) (β α : ℝ)
    (V : Link 4 n → SU2) (X : Tangent n) :
    positiveReferenceHamiltonian n j β α V X=
      hamiltonian n β α V X+β*pairEnergy n j V univ X-
        (β*(1-wilsonReserve))*selectedEnergy n V univ X := by
  rw [positiveReferenceHamiltonian_eq]
  have hs : selectedEnergy n V univ X=
      SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (rootedChart n V X) := by
    simp only [selectedEnergy,SU2WilsonAssembly.ScaleTwo.totalAction_apply]
    rfl
  have hcost : hamiltonian n β α V X=
      β*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (rootedChart n V X)+
        (∑ l : Link 4 n,relativeKernelCost (α*β) (mean (rootedChart n V X) l) (V l))+
        ∑ i : RootIndex n,haarPotential (X i) := by
    simp only [hamiltonian,fixedLogHamiltonian,fixedChartCost,historyCost_zero,jointCost,
      fixedChart,fixedRootMap]
    rfl
  rw [hcost]
  unfold WilsonConditionalReserve.reserveLogHamiltonian WilsonConditionalReserve.reserveHamiltonian
  rw [hs]
  ring

lemma positiveReferenceHamiltonian_second_upper (n j : ℕ) {α β r : ℝ}
    (hα : 0≤α) (hα8 : α≤8) (hβ : 1≤β) (hr : 0≤r) (hrsmall : r≤1/66)
    (V : Link 4 n → SU2) (B A : Tangent n) (hB : ∀ i,‖B i‖≤r)
    {θ : ℝ} (hθ : 0≤θ)
    (hF : ∀ p : Plaquette 4 (doubleIndex n),‖physicalChord n V p B‖≤θ) :
    deriv (deriv (fun t : ℝ => positiveReferenceHamiltonian n j β α V (B+t • A))) 0≤
      β*(sharpHessianUpper+9648+
        48*(1024+2*WilsonCovariantPrincipalBound.defectBudget (doubleIndex n) θ)+
        pairContactBudget*θ+sourceMassBudget*θ^2)*mass A := by
  have hB1 : ∀ i,‖B i‖≤1 := fun i => (hB i).trans (by linarith)
  have hH := logHamiltonian_second_bound_sharp n hα hα8 hβ hr hrsmall V B A hB
  have hP := pairEnergy_second_upper n j V B A hB1 hθ hF univ
  have hS := selectedEnergy_hessian_bound n V univ B A hB1
  have heS := deriv2_ray_at (((contDiff_selectedEnergy n V univ).of_le (by simp)).contDiffAt (x:=B)) A
  rw [←heS] at hS
  have hcH : ContDiffAt ℝ 2 (fun t : ℝ => hamiltonian n β α V (B+t • A)) 0 := by
    have hh : ContDiffAt ℝ 2 (hamiltonian n β α V) ((fun t : ℝ => B+t • A) 0) := by
      simpa only [zero_smul,add_zero] using contDiffAt_hamiltonian n β α V B hr hrsmall hB
    exact hh.comp 0 (by fun_prop)
  have hcP : ContDiffAt ℝ 2 (fun t : ℝ => β*pairEnergy n j V univ (B+t • A)) 0 := by
    have hc : ContDiff ℝ 2 (pairEnergy n j V univ) := (contDiff_pairEnergy n j V univ).of_le (by simp)
    fun_prop
  have hcS : ContDiffAt ℝ 2 (fun t : ℝ => (-(β*(1-wilsonReserve)))*selectedEnergy n V univ (B+t • A)) 0 := by
    have hc : ContDiff ℝ 2 (selectedEnergy n V univ) := (contDiff_selectedEnergy n V univ).of_le (by simp)
    fun_prop
  have he : (fun t : ℝ => positiveReferenceHamiltonian n j β α V (B+t • A))=
      (fun t => (hamiltonian n β α V (B+t • A)+β*pairEnergy n j V univ (B+t • A))+
        (-(β*(1-wilsonReserve)))*selectedEnergy n V univ (B+t • A)) := by
    funext t
    simpa only [neg_mul,sub_eq_add_neg] using positiveReferenceHamiltonian_eq_primitive n j β α V (B+t • A)
  rw [he,deriv_deriv_add_of_contDiffAt (hcH.add hcP) hcS,
    deriv_deriv_add_of_contDiffAt hcH hcP,deriv2_const_mul,deriv2_const_mul]
  change |deriv (deriv (fun t : ℝ => hamiltonian n β α V (B+t • A))) 0|≤
    β*sharpHessianUpper*mass A at hH
  have hβ0 : 0≤β := by linarith
  have hmass : 0≤mass A := sum_nonneg (fun _ _ => sq_nonneg _)
  have hres : 0≤1-wilsonReserve ∧ 1-wilsonReserve≤1 := by
    unfold wilsonReserve
    norm_num
  have hSb : |(1-wilsonReserve)*deriv (deriv (fun t : ℝ => selectedEnergy n V univ (B+t • A))) 0|≤9648*mass A := by
    rw [abs_mul,abs_of_nonneg hres.1]
    exact (mul_le_mul_of_nonneg_left hS hres.1).trans
      (mul_le_of_le_one_left (by positivity : (0:ℝ)≤9648*mass A) hres.2)
  have h1 := mul_le_mul_of_nonneg_left hP hβ0
  have h2 := mul_le_mul_of_nonneg_left (abs_le.mp hSb).1 hβ0
  linarith only [(abs_le.mp hH).2,h1,h2]

/-- A single curvature threshold pays all reference derivative and action contacts. -/
def operatorCurvatureThreshold : ℝ :=
  min 1 (1/(1+pairContactBudget+sourceMassBudget))

lemma operatorCurvatureThreshold_pos : 0<operatorCurvatureThreshold := by
  unfold operatorCurvatureThreshold
  positivity [WilsonConditionalReferenceCoercivity.pairContactBudget_nonneg,sourceMassBudget_nonneg]

lemma operator_contacts_le_one {θ : ℝ} (hθ : 0≤θ) (hsmall : θ≤operatorCurvatureThreshold) :
    pairContactBudget*θ+sourceMassBudget*θ^2≤1 := by
  have hθ1 : θ≤1 := hsmall.trans (min_le_left _ _)
  have hθd : θ≤1/(1+pairContactBudget+sourceMassBudget) := hsmall.trans (min_le_right _ _)
  have hd : 0<1+pairContactBudget+sourceMassBudget := by
    positivity [WilsonConditionalReferenceCoercivity.pairContactBudget_nonneg,sourceMassBudget_nonneg]
  have hp : θ*(1+pairContactBudget+sourceMassBudget)≤1 := (le_div_iff₀ hd).mp hθd
  have hs : θ^2≤θ := by nlinarith only [hθ,hθ1]
  have hm := mul_le_mul_of_nonneg_left hs sourceMassBudget_nonneg
  nlinarith only [hp,hm,hθ]

/-- The fixed counting upper constant includes the normalized kernel and Haar chart cost. -/
def referenceHessianUpper : ℝ := sharpHessianUpper+65536

lemma source_derivative_counting_upper (n j : ℕ) (V : Link 4 n → SU2)
    (B A : Tangent n) (hB : ∀ i,‖B i‖≤1) {θ : ℝ} (hθ : 0≤θ)
    (hsmall : θ≤operatorCurvatureThreshold)
    (hdefect : WilsonCovariantPrincipalBound.defectBudget (doubleIndex n) θ≤1)
    (hF : ∀ p : Plaquette 4 (doubleIndex n),‖physicalChord n V p B‖≤θ)
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    ‖fderiv ℝ (WilsonCurvatureSource.referenceCurvature n j V T) B A‖^2≤65536*mass A := by
  have h := referenceCurvature_derivative_upper n j V B A hB hθ hF T
  have hm := physicalDerivativeMass_le n V B A
  have hc := operator_contacts_le_one hθ hsmall
  have hcm : 0≤pairContactBudget*θ := mul_nonneg pairContactBudget_nonneg hθ
  have ht : sourceMassBudget*θ^2≤1 := by linarith only [hc,hcm]
  have hp := mul_le_mul_of_nonneg_left hm
    (show 0≤2*(1024+2*WilsonCovariantPrincipalBound.defectBudget (doubleIndex n) θ) by
      positivity [WilsonCovariantPrincipalBound.defectBudget_nonneg (doubleIndex n) hθ])
  have hmass : 0≤mass A := sum_nonneg (fun _ _ => sq_nonneg _)
  have hs := mul_le_mul_of_nonneg_right ht hmass
  have hM := mul_le_mul_of_nonneg_right hdefect hmass
  nlinarith only [h,hp,hs,hM,hmass]

/-- A volume- and depth-independent Hessian upper bound for the constructed reference. -/
theorem positiveReferenceHamiltonian_second_bound (n j : ℕ) {α β r : ℝ}
    (hα : 0≤α) (hα8 : α≤8) (hβ : 1≤β) (hr : 0≤r) (hrsmall : r≤1/66)
    (V : Link 4 n → SU2) (B A : Tangent n) (hB : ∀ i,‖B i‖≤r)
    {θ : ℝ} (hθ : 0≤θ) (hsmall : θ≤operatorCurvatureThreshold)
    (hdefect : WilsonCovariantPrincipalBound.defectBudget (doubleIndex n) θ≤1)
    (hF : ∀ p : Plaquette 4 (doubleIndex n),‖physicalChord n V p B‖≤θ) :
    deriv (deriv (fun t : ℝ => positiveReferenceHamiltonian n j β α V (B+t • A))) 0≤
      β*referenceHessianUpper*mass A := by
  have h := positiveReferenceHamiltonian_second_upper n j hα hα8 hβ hr hrsmall V B A hB hθ hF
  have hc := operator_contacts_le_one hθ hsmall
  have hb0 : 0≤β := by linarith
  have hmass : 0≤mass A := sum_nonneg (fun _ _ => sq_nonneg _)
  have hbm : 0≤β*mass A := mul_nonneg hb0 hmass
  have hmc := mul_le_mul_of_nonneg_right hc hbm
  have hmd := mul_le_mul_of_nonneg_right hdefect hbm
  unfold referenceHessianUpper
  nlinarith only [h,hmc,hmd,hbm]

lemma positiveReferenceHamiltonian_hessian_upper (n j : ℕ) {α β r : ℝ}
    (hα : 0≤α) (hα8 : α≤8) (hβ : 1≤β) (hr : 0≤r) (hrsmall : r≤1/66)
    (V : Link 4 n → SU2) (B A : Tangent n) (hB : ∀ i,‖B i‖≤r)
    {θ : ℝ} (hθ : 0≤θ) (hsmall : θ≤operatorCurvatureThreshold)
    (hdefect : WilsonCovariantPrincipalBound.defectBudget (doubleIndex n) θ≤1)
    (hF : ∀ p : Plaquette 4 (doubleIndex n),‖physicalChord n V p B‖≤θ) :
    fderiv ℝ (fderiv ℝ (positiveReferenceHamiltonian n j β α V)) B A A≤
      β*referenceHessianUpper*mass A := by
  have h := positiveReferenceHamiltonian_second_bound n j hα hα8 hβ hr hrsmall V B A hB hθ hsmall hdefect hF
  have hc := contDiffAt_positiveReferenceHamiltonian n j β α V B hr (by linarith) hB
  rw [deriv2_ray_at hc A] at h
  exact h

/-- Coupling floor chosen before volume, depth, background, chart point or source anchors. -/
def operatorCouplingFloor (p : ℝ) : ℝ :=
  max 1 (max ((2*WilsonCovariantFourierProduct.curvatureBudget*p)^2)
    ((p/operatorCurvatureThreshold)^2))

lemma operatorCouplingFloor_one (p : ℝ) : 1≤operatorCouplingFloor p := le_max_left _ _

lemma operator_thermal_curvature {p β : ℝ} (hp : 0≤p) (hβ : operatorCouplingFloor p≤β) :
    p/Real.sqrt β≤operatorCurvatureThreshold := by
  have hb : 1≤β := (operatorCouplingFloor_one p).trans hβ
  have hβp : 0<β := by linarith
  have hs : 0<Real.sqrt β := Real.sqrt_pos.mpr hβp
  have hsq : (p/operatorCurvatureThreshold)^2≤β :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hβ
  have hh : p/operatorCurvatureThreshold≤Real.sqrt β := by
    apply (sq_le_sq₀ (div_nonneg hp operatorCurvatureThreshold_pos.le) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hβp.le]
    exact hsq
  apply (div_le_iff₀ hs).mpr
  have hm := (div_le_iff₀ operatorCurvatureThreshold_pos).mp hh
  simpa only [mul_comm] using hm

/-- Both bounds hold at the thermal scale with an explicit coupling and side threshold.
The winding term is kept and is made small by the stated side condition. -/
theorem reference_thermal_bounds (p β : ℝ) (hp : 0≤p)
    (hβ : operatorCouplingFloor p≤β) (n j : ℕ)
    (hside : windingSideFloor 1≤(doubleIndex n+3:ℝ))
    {α r : ℝ} (hα : 0≤α) (hα8 : α≤8) (hr : 0≤r) (hrsmall : r≤1/66)
    (V : Link 4 n → SU2) (B A : Tangent n) (hB : ∀ i,‖B i‖≤r)
    (hF : ∀ q : Plaquette 4 (doubleIndex n),‖physicalChord n V q B‖≤p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    ‖fderiv ℝ (WilsonCurvatureSource.referenceCurvature n j V T) B A‖^2≤65536*mass A ∧
    fderiv ℝ (fderiv ℝ (positiveReferenceHamiltonian n j β α V)) B A A≤
      β*referenceHessianUpper*mass A := by
  have hb : 1≤β := (operatorCouplingFloor_one p).trans hβ
  have hθ : 0≤p/Real.sqrt β := div_nonneg hp (Real.sqrt_nonneg _)
  have hc := operator_thermal_curvature hp hβ
  have hfloor : (2*WilsonCovariantFourierProduct.curvatureBudget*p)^2≤β :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hβ
  have hd := thermal_defect_le p 1 β hp (by norm_num) hb (by simpa only [div_one] using hfloor) hside
  exact ⟨source_derivative_counting_upper n j V B A (fun i => (hB i).trans (by linarith)) hθ hc hd hF T,
    positiveReferenceHamiltonian_hessian_upper n j hα hα8 hb hr hrsmall V B A hB hθ hc hd hF⟩

end Mettapedia.QuantumTheory.YangMills.WilsonConditionalOperatorBounds
