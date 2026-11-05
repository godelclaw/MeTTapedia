/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonConditionalReferenceSource

/-!
# Reference-source means from local coordinate moments

The positive nonlinear reference is bounded by twice its retained-field
value plus a local quadratic cost. The cost retains the actual ordered
connector supports. Integration therefore replaces an unknown curvature
mean by explicit retained curvature and local coordinate second moments.
No uniform payment of these retained-field costs is asserted.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 512
open Finset Set MeasureTheory
open scoped Classical Quaternion Topology ContDiff InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonReferenceMomentCost
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonCoordinates
open SU2WilsonAveragedBlock SU2WilsonAveragedRooted SU2WilsonAveragedSmallFieldVariance
open SU2WilsonAveragedRegional
open SU2WilsonAveragedConditionalLocality WilsonConditionalReference WilsonKineticReference
open Mettapedia.ProbabilityTheory.LocalConvexity

/-- Positive selected-anchor cost, with connector supports left explicit. -/
def coordinateCost (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    (m : RootIndex n→ℝ) : ℝ :=
  144*wilsonReserve*(∑p∈T,∑i∈factorSupport n 0 (.inl p),m i)+
    9*(∑p∈T,∑y : Site 4 (doubleIndex n),∑z : Site 4 (doubleIndex n),
      WilsonKineticResponse.pairJetMajorant j p y z 2*(∑i∈pairRootSupport n p y z,m i))

lemma coordinateCost_mono (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    {m m' : RootIndex n→ℝ} (h : ∀i,m i≤m' i) : coordinateCost n j T m≤coordinateCost n j T m' := by
  unfold coordinateCost
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by positivity [wilsonReserve_pos])
    exact sum_le_sum (fun p _=>sum_le_sum (fun i _=>h i))
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact sum_le_sum (fun p _=>sum_le_sum (fun y _=>sum_le_sum (fun z _=>
      mul_le_mul_of_nonneg_left (sum_le_sum (fun i _=>h i))
        (WilsonKineticResponse.pairJetMajorant_nonneg j p y z 2))))

lemma coordinateCost_nonneg (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    {m : RootIndex n→ℝ} (h : ∀i,0≤m i) : 0≤coordinateCost n j T m := by
  have hm:=coordinateCost_mono n j T h
  simpa [coordinateCost] using hm

lemma hessian_local (n j : ℕ) (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n)))
    (B A : Tangent n) (hB : ∀i,‖B i‖≤1) :
    |iteratedFDeriv ℝ 2 (referenceEnergy n j V T) B ![A,A]|≤
      coordinateCost n j T (fun i=>‖A i‖^2) := by
  have hw : |fderiv ℝ (fderiv ℝ (WilsonConditionalSources.selectedEnergy n V T)) B A A|≤
      144*(∑p∈T,∑i∈factorSupport n 0 (.inl p),‖A i‖^2):=by
    rw [WilsonConditionalSources.hessian_selectedEnergy]
    apply (abs_sum_le_sum_abs _ _).trans
    rw [mul_sum]
    apply sum_le_sum
    intro p _
    simpa only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one] using
      WilsonConditionalThird.finePlaquetteMark_hessian_local n V B A hB p
  have hp:=pairEnergy_hessian_local_sum n j V T B A hB
  change |iteratedFDeriv ℝ 2 (fun X : Tangent n=>energy j T (rootedChart n V X)) B ![A,A]|≤_
  rw [energy_eq_wilson_add_pairs]
  have hc:=WilsonConditionalSources.contDiff_selectedEnergy n V T
  have hpC:=contDiff_pairEnergy n j V T
  change |iteratedFDeriv ℝ 2 ((fun X : Tangent n=>wilsonReserve •
    WilsonConditionalSources.selectedEnergy n V T X)+pairEnergy n j V T) B ![A,A]|≤_
  rw [iteratedFDeriv_add_apply ((hc.const_smul wilsonReserve).of_le (by simp)).contDiffAt
    (hpC.of_le (by simp)).contDiffAt]
  change |((iteratedFDeriv ℝ 2 (fun X : Tangent n=>wilsonReserve •
    WilsonConditionalSources.selectedEnergy n V T X) B)+iteratedFDeriv ℝ 2 (pairEnergy n j V T) B) ![A,A]|≤_
  rw [iteratedFDeriv_const_smul_apply' (hc.of_le (by simp)).contDiffAt]
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos wilsonReserve_pos]
  have hw':=mul_le_mul_of_nonneg_left hw wilsonReserve_pos.le
  simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one] at *
  exact (add_le_add hw' hp).trans_eq (by unfold coordinateCost pairSquareForm;ring)

lemma value_remainder (n j : ℕ) (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n)))
    (A : Tangent n) (hA : ∀i,‖A i‖≤1) :
    |referenceEnergy n j V T A-referenceEnergy n j V T 0-
      fderiv ℝ (referenceEnergy n j V T) 0 A|≤coordinateCost n j T (fun i=>‖A i‖^2) := by
  have h:=quadratic_taylor_remainder_le (referenceEnergy n j V T) 0 A
    (coordinateCost_nonneg n j T (fun i=>sq_nonneg ‖A i‖))
    (fun t ht=>((contDiff_energy n j V T).of_le (by simp : (2:ℕ∞ω)≤ω)).contDiffAt)
    (fun t ht=>hessian_local n j V T _ A (fun i=>by
      simp only [zero_add,Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (hA i)))
  simpa only [zero_add] using h

/-- Positivity cancels the linear term by comparing opposite coordinates. -/
theorem energy_le_reference_add_local (n j : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (A : Tangent n) (hA : ∀i,‖A i‖≤1) :
    referenceEnergy n j V T A≤2*referenceEnergy n j V T 0+
      2*coordinateCost n j T (fun i=>‖A i‖^2) := by
  have hp:=(abs_le.mp (value_remainder n j V T A hA)).2
  have hn:=(abs_le.mp (value_remainder n j V T (-A) (fun i=>by simpa using hA i))).2
  simp only [Pi.neg_apply,norm_neg,map_neg] at hn
  have hnon:=energy_nonneg j T (rootedChart n V (-A))
  change 0≤referenceEnergy n j V T (-A) at hnon
  linarith only [hp,hn,hnon]

lemma continuous_cost (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) :
    Continuous (fun A : Tangent n=>coordinateCost n j T (fun i=>‖A i‖^2)):=by
  unfold coordinateCost
  fun_prop

lemma integral_cost_of_integrable (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (m : X→RootIndex n→ℝ)
    (hi : ∀i,Integrable (fun A=>m A i) μ) :
    (∫A,coordinateCost n j T (m A) ∂μ)=
      coordinateCost n j T (fun i=>∫A,m A i ∂μ) := by
  unfold coordinateCost
  rw [integral_add]
  · simp_rw [integral_const_mul]
    congr 2
    · rw [integral_finsetSum]
      · apply sum_congr rfl
        intro p hp
        exact integral_finsetSum _ (fun i _=>hi i)
      · intro p _
        exact integrable_finsetSum _ (fun i _=>hi i)
    · rw [integral_finsetSum]
      · apply sum_congr rfl
        intro p hp
        rw [integral_finsetSum]
        · apply sum_congr rfl
          intro y _
          rw [integral_finsetSum]
          · apply sum_congr rfl
            intro z _
            rw [integral_const_mul,integral_finsetSum _ (fun i _=>hi i)]
          · intro z _
            exact (integrable_finsetSum _ (fun i _=>hi i)).const_mul _
        · intro y _
          exact integrable_finsetSum _ (fun z _=>(integrable_finsetSum _ (fun i _=>hi i)).const_mul _)
      · intro p _
        exact integrable_finsetSum _ (fun y _=>integrable_finsetSum _ (fun z _=>
          (integrable_finsetSum _ (fun i _=>hi i)).const_mul _))
  · exact (integrable_finsetSum _ (fun p _=>integrable_finsetSum _ (fun i _=>hi i))).const_mul _
  · exact (integrable_finsetSum _ (fun p _=>integrable_finsetSum _ (fun y _=>integrable_finsetSum _
      (fun z _=>(integrable_finsetSum _ (fun i _=>hi i)).const_mul _)))).const_mul _

lemma integral_cost (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    (μ : Measure (Tangent n)) (hi : ∀i,Integrable (fun A : Tangent n=>‖A i‖^2) μ) :
    (∫A,coordinateCost n j T (fun i=>‖A i‖^2) ∂μ)=
      coordinateCost n j T (fun i=>∫A,‖A i‖^2 ∂μ) := by
  exact integral_cost_of_integrable n j T μ (fun A i=>‖A i‖^2) hi

/-- The actual normalized reference mean is paid by retained curvature
and coordinate moments; it is not set to zero. -/
theorem mean_energy_le (n j : ℕ) (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n)))
    (H : Tangent n→ℝ) {r : ℝ} (hr : 0<r) (hr1 : r≤1)
    (hH : ContinuousOn H (Metric.closedBall 0 r)) (m : RootIndex n→ℝ)
    (hm : ∀i,(∫A,‖A i‖^2 ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun A=>-H A)))≤m i) :
    (∫A,referenceEnergy n j V T A ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun A=>-H A)))≤
      2*referenceEnergy n j V T 0+2*coordinateCost n j T m := by
  let μ:=(volume.restrict (Metric.closedBall (0 : Tangent n) r)).tilted (fun A=>-H A)
  have hprob : IsProbabilityMeasure μ:=by
    dsimp only [μ]
    rw [Mettapedia.ProbabilityTheory.LogConcave.volume_restrict_closedBall_eq_ball _ hr.ne']
    exact Mettapedia.ProbabilityTheory.LogConcave.ball_tilted_probability _ hr hH
  have hK:=isCompact_closedBall (0 : Tangent n) r
  have hi (i : RootIndex n) : Integrable (fun A : Tangent n=>‖A i‖^2) μ:=
    (Mettapedia.ProbabilityTheory.LogConcave.memLp_tilted_compact volume (fun A=>-H A) _ (by fun_prop) hK 1).integrable le_rfl
  have hcost : Integrable (fun A : Tangent n=>coordinateCost n j T (fun i=>‖A i‖^2)) μ:=
    (Mettapedia.ProbabilityTheory.LogConcave.memLp_tilted_compact volume (fun A=>-H A) _ (continuous_cost n j T) hK 1).integrable le_rfl
  have henergy : Integrable (referenceEnergy n j V T) μ:=
    (Mettapedia.ProbabilityTheory.LogConcave.memLp_tilted_compact volume (fun A=>-H A) _ (contDiff_energy n j V T).continuous hK 1).integrable le_rfl
  have hbound : (∫A,referenceEnergy n j V T A ∂μ)≤
      ∫A,2*referenceEnergy n j V T 0+2*coordinateCost n j T (fun i=>‖A i‖^2) ∂μ:=by
    apply integral_mono_ae henergy ((integrable_const _).add (hcost.const_mul _))
    apply (tilted_absolutelyContinuous _ _).ae_le
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with A hA
    exact energy_le_reference_add_local n j V T A (fun i=>(norm_le_pi_norm A i).trans
      ((by simpa only [Metric.mem_closedBall,dist_zero_right] using hA : ‖A‖≤r).trans hr1))
  rw [integral_add (integrable_const _) (hcost.const_mul _)] at hbound
  simp only [integral_const_mul,integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at hbound
  rw [integral_cost n j T μ hi] at hbound
  exact hbound.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (coordinateCost_mono n j T hm) (show (0:ℝ)≤2 by norm_num)))


lemma coordinateCost_add (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    (a b : RootIndex n→ℝ) :
    coordinateCost n j T (fun i=>a i+b i)=coordinateCost n j T a+coordinateCost n j T b := by
  simp only [coordinateCost,sum_add_distrib,mul_add]
  ring

lemma coordinateCost_mul (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    (a : RootIndex n→ℝ) (c : ℝ) : coordinateCost n j T (fun i=>c*a i)=c*coordinateCost n j T a := by
  simp only [coordinateCost,←mul_sum]
  simp_rw [mul_left_comm _ c,←mul_sum]
  ring

def anchorBudget : ℝ:=144*wilsonReserve*33+9*WilsonKineticResponse.pairResponseBudget 3

lemma anchorBudget_pos : 0<anchorBudget := by
  unfold anchorBudget WilsonKineticResponse.pairResponseBudget
  positivity [wilsonReserve_pos,WilsonKineticResponse.responseOrder_pos 3]

/-- One fixed constant pays the coordinate multiplicities per selected
anchor, including the nonlocal connector terms. -/
lemma coordinateCost_const_le (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    {a : ℝ} (ha : 0≤a) : coordinateCost n j T (fun _=>a)≤anchorBudget*a*(T.card:ℝ) := by
  have hW : (∑p∈T,∑i∈factorSupport n 0 (.inl p),a)≤33*a*(T.card:ℝ):=by
    calc
      _≤∑p∈T,33*a:=by
        apply sum_le_sum
        intro p _
        simp only [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_factorSupport_le n 0 (.inl p)) ha
      _=_:=by simp only [sum_const,nsmul_eq_mul];ring
  have hP : (∑p∈T,∑y : Site 4 (doubleIndex n),∑z : Site 4 (doubleIndex n),
      WilsonKineticResponse.pairJetMajorant j p y z 2*(∑i∈pairRootSupport n p y z,a))≤
        WilsonKineticResponse.pairResponseBudget 3*a*(T.card:ℝ):=by
    calc
      _≤∑p∈T,∑y : Site 4 (doubleIndex n),∑z : Site 4 (doubleIndex n),
          WilsonKineticResponse.pairJetMajorant j p y z 3*a:=by
        apply sum_le_sum
        intro p _
        apply sum_le_sum
        intro y _
        apply sum_le_sum
        intro z _
        simp only [sum_const,nsmul_eq_mul,←mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (WilsonConditionalReferenceSource.pair_majorant_mul_root_card_le n j p y z 2) ha
      _≤∑p∈T,WilsonKineticResponse.pairResponseBudget 3*a:=by
        apply sum_le_sum
        intro p _
        simp only [←sum_mul]
        exact mul_le_mul_of_nonneg_right (pair_majorant_sum_le j p 3) ha
      _=_:=by simp only [sum_const,nsmul_eq_mul];ring
  have h:=add_le_add (mul_le_mul_of_nonneg_left hW
    (show 0≤144*wilsonReserve by positivity [wilsonReserve_pos]))
    (mul_le_mul_of_nonneg_left hP (show (0:ℝ)≤9 by norm_num))
  exact h.trans_eq (by unfold anchorBudget;ring)

end Mettapedia.QuantumTheory.YangMills.WilsonReferenceMomentCost
