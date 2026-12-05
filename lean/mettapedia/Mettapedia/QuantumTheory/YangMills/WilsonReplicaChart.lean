/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonReplicaPartition
import Mettapedia.QuantumTheory.YangMills.WilsonReplicaPaths
import Mettapedia.QuantumTheory.YangMills.WilsonWeightedHistoryCenter

/-!
# Exact regular Wilson shell estimates

The compact logarithmic chart and the product of cap-conditioned Haar
measures carry the same normalized interpolation. The exterior factor
and its Haar Jacobian enter as constants for each endpoint cost.
This identity gives decay of mixed boundary increments and an explicit
envelope for the paired shell factors.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

open Finset MeasureTheory Filter
open scoped Classical Topology

namespace Mettapedia.QuantumTheory.YangMills.WilsonReplicaChart

open SU2WilsonBlockPilot (SU2)
open SU2WilsonAveragedBlock (Field)
open SU2WilsonCoordinates (Vector expChart logChart logChart_expChart logDomain logHaar smallHaar smallHaar_probability
  measurableSet_chartBall measurePreserving_smallHaar pi_cond_logHaar_ball_eq haarJacobian productJacobian productJacobian_pos
  potential_expChart chartBall norm_logChart_lt_of_mem_chartBall quaternion norm_quaternion_sub_one_sq)
open SU2WilsonBlockIntegration (potential potential_bounds)
open SU2WilsonAveragedFixedRoot (fixedCost fixedWeight referenceFamily)
open WilsonDyadicGeometry (scaleIndex)
open WilsonMaxwellBlock (lowerSite)
open SU2WilsonAveragedRootedHistory (NoiseIndex NoiseConfig)
open SU2WilsonAveragedRegional (collar touching regionLaw regionLaw_collar regionLaw_probability
  regionWeight regionWeight_pos fineSupport)
open SU2WilsonAveragedResolvent (origin projectLink)
open WilsonCurrentSourceGeometry (factorSupport_distance factorSupport_anchor_distance)
open StrongCouplingCrossing (Link Plaquette holonomy linkAt)
open WilsonHistoryLocalConfinement (upperCostFactor upperCostFactor_pos curvedHessianRate
  curvedRegularRadius fluctuationPlaquettes retainedPlaquette referenceFamily_action_le_retainedPlaquette
  referenceDebit referenceDebit_le_of_retained)
open WilsonWeightedHistoryHessian (rowBudget curvedRegularRadius_le)
open WilsonWeightedHistoryCenter (centerDisplacementBound exists_pinned_stationary_center_on_support)
open SU2WilsonAveragedFiniteEnergy (fixedWeight_pos)
open SU2WilsonAveragedSmallFieldHessian (fixedLogHamiltonian exp_neg_fixedLogHamiltonian)
open SU2WilsonAveragedSmallFieldVariance (exp_freeze contDiffAt_logHamiltonian)
open Mettapedia.ProbabilityTheory.LogConcave (freezeCoordinates freezeCoordinates_apply closedBallPiInclusion
  contDiff_freezeCoordinates norm_freezeCoordinates_le)
open Mettapedia.ProbabilityTheory.ConditionalMoments (measurePreserving_tilted_measurable tilted_add_const)
open WilsonCollarSpatial (Chart HistoryBoundsOn affineWeight abs_affineExpectation_sub_le)
open WilsonCollarNormalization (chartBall_eq_potential_lt)
open WilsonCollarPartition (interactingCostMap exteriorCost fixedCost_eq_interacting_add_exterior
  exteriorCost_update_eq abs_interactingCost_sub_le interactingCostMap_sub_depends
  interactingCost_rectangle regionalLogPartition interactingWeight_eq_of_collar interactingWeight_apply)
open WilsonReplicaPartition (abs_regionalLogPartition_mixed_le_of_covariance
  disjoint_touching_singletons_of_far patchedExterior patchedExterior_apply earlierBall earlierBall_mono
  exteriorIncrement shellIncrement abs_regional_shellIncrement_le shellActivation shellActivation_spec
  abs_insertions_le)
open WilsonReplicaPaths (volumeFactor volumeFactor_pos volumeFactor_nonneg flagBound
  rootBall mem_rootBall card_rootBall_le)
open WilsonBlockElimination (normalizedLaw normalizedLaw_eq_tilted_log expectation
  integral_normalizedLaw covariance_normalizedLaw)
open _root_.ProbabilityTheory (variance covariance covariance_map variance_le_sq_of_bounded)
open SU2WilsonSmallField.Spatial (FiniteRangeGibbs)
open SU2WilsonSmallField (log_productJacobian_freeze)
open SU2WilsonAssembly.ScaleTwo (plaquetteAction plaquetteAction_apply)

variable {κ : Type*} [Fintype κ]

def exteriorGroup (R : Chart κ) (k : κ) : NoiseConfig R.n R.j :=
  fun i => expChart (R.exterior k i)

def groupReference (R : Chart κ) : Measure (R.region → SU2) :=
  Measure.pi (fun _ : R.region => smallHaar R.r)

theorem groupReference_probability (R : Chart κ) : IsProbabilityMeasure (groupReference R) := by
  let _ := smallHaar_probability R.radius_pos R.radius_le_pi
  unfold groupReference
  infer_instance

def groupCost (R : Chart κ) : C(R.region → SU2, ℝ) :=
  ∑ k, R.coefficient k • interactingCostMap R.β R.α R.retained R.region (exteriorGroup R k)

private def exteriorOffset (R : Chart κ) (k : κ) : ℝ :=
  exteriorCost R.β R.α R.retained R.region (exteriorGroup R k) -
    ∑ i : {i : NoiseIndex R.n R.j // i ∉ R.region}, Real.log (haarJacobian (R.exterior k i))

private theorem component_eq_on_chart (R : Chart κ) (k : κ) (A : R.region → Vector)
    (ha : ∀ i, ‖A i‖ < Real.pi) :
    -R.component k A = Real.log (productJacobian A) -
      interactingCostMap R.β R.α R.retained R.region (exteriorGroup R k) (fun i => expChart (A i)) -
      exteriorOffset R k := by
  let b := R.exterior k
  let D := R.region
  have hb (i : NoiseIndex R.n R.j) (hi : i ∉ D) : ‖b i‖ < Real.pi :=
    ((R.exterior_le k i hi).trans R.bounds.radius_le).trans_lt
      (by linarith only [Real.pi_gt_three])
  have hfull : freezeCoordinates D b A ∈ logDomain (NoiseIndex R.n R.j) := by
    intro i _
    simp only [Metric.mem_ball,dist_zero_right,freezeCoordinates_apply]
    split_ifs with hi
    · exact ha ⟨i,hi⟩
    · exact hb i hi
  have hh := congrArg Real.log (exp_neg_fixedLogHamiltonian R.β R.α R.retained
    (freezeCoordinates D b A) hfull)
  rw [Real.log_exp, Real.log_mul (productJacobian_pos hfull).ne'
    (fixedWeight_pos R.n R.j R.β R.α R.retained _).ne',
    log_productJacobian_freeze D b hb A ha, exp_freeze R.n R.j D b A] at hh
  change -R.component k A = Real.log (productJacobian A) +
    (∑ i : {i : NoiseIndex R.n R.j // i ∉ R.region}, Real.log (haarJacobian (R.exterior k i))) +
       Real.log (Real.exp (-fixedCost R.n R.j R.β R.α R.retained
         (Function.updateFinset (exteriorGroup R k) R.region (fun i => expChart (A i))))) at hh
  rw [Real.log_exp, fixedCost_eq_interacting_add_exterior R.β R.α R.retained R.region,
    exteriorCost_update_eq] at hh
  change -R.component k A = Real.log (productJacobian A) -
    interactingCostMap R.β R.α R.retained R.region (exteriorGroup R k) (fun i => expChart (A i)) -
    exteriorOffset R k
  unfold exteriorOffset
  exact hh.trans (by unfold interactingCostMap; simp only [ContinuousMap.coe_mk]; ring)

/-- The compact chart of any convex combination of actual exterior
costs pushes to the corresponding tilt of the product of chart Haar
measures. The complete exterior constants cancel by normalization. -/
theorem measurePreserving_groupCost (R : Chart κ) :
    MeasurePreserving R.groupField R.system.law
      ((groupReference R).tilted (fun u => -groupCost R u)) := by
  let f (A : R.region → Vector) (i : R.region) := expChart (A i)
  let μ := (volume : Measure (R.region → Vector)).restrict (Metric.ball 0 R.r)
  let J (A : R.region → Vector) := Real.log (productJacobian A)
  let c := ∑ k, R.coefficient k * exteriorOffset R k
  have ha (A : R.region → Vector) (hA : A ∈ Metric.ball 0 R.r) (i : R.region) :
      ‖A i‖ < Real.pi := by
    have hn : ‖A‖ < R.r := by simpa only [Metric.mem_ball, dist_zero_right] using hA
    exact ((norm_le_pi_norm A i).trans_lt hn).trans_le R.radius_le_pi
  have hj (A : R.region → Vector) (hA : A ∈ Metric.ball 0 R.r) :
      0 < productJacobian A := productJacobian_pos (fun i _ => by
        simpa only [Metric.mem_ball, dist_zero_right] using ha A hA i)
  have hbase : MeasurePreserving f (μ.tilted J) (groupReference R) := by
    let _ := smallHaar_probability R.radius_pos R.radius_le_pi
    change MeasurePreserving f
      ((volume.restrict (Metric.ball (0:R.region → Vector) R.r)).tilted (fun A => Real.log (productJacobian A))) _
    rw [← pi_cond_logHaar_ball_eq R.radius_pos R.radius_le_pi]
    exact measurePreserving_pi _ _ (fun _ => measurePreserving_smallHaar R.radius_le_pi)
  have hJ : Continuous (productJacobian (ι:=R.region)) := by unfold productJacobian; fun_prop
  have hi : Integrable (fun A => Real.exp (J A)) μ :=
    ((hJ.continuousOn.integrableOn_compact (isCompact_closedBall (0:R.region → Vector) R.r)).mono_set
      Metric.ball_subset_closedBall).congr ((ae_restrict_mem measurableSet_ball).mono
        (fun A hA => (Real.exp_log (hj A hA)).symm))
  have h := measurePreserving_tilted_measurable hbase (fun u => -groupCost R u)
    (groupCost R).continuous.measurable.neg
  rw [tilted_tilted hi] at h
  have hmu : μ.tilted (J + (fun u => -groupCost R u) ∘ f) = R.law := by
    change μ.tilted (J + (fun u => -groupCost R u) ∘ f) =
      μ.tilted (fun A => -R.hamiltonian A)
    rw [← tilted_add_const μ (fun A => -R.hamiltonian A) c]
    apply tilted_congr
    filter_upwards [ae_restrict_mem measurableSet_ball] with A hA
    change J A - groupCost R (f A) = -R.hamiltonian A + c
    have hc : -R.hamiltonian A =
        ∑ k, R.coefficient k * (J A -
          interactingCostMap R.β R.α R.retained R.region (exteriorGroup R k) (f A) -
          exteriorOffset R k) := by
      simp only [Chart.hamiltonian, ← sum_neg_distrib, ← mul_neg]
      exact sum_congr rfl (fun k _ => congrArg (fun x => R.coefficient k*x)
        (component_eq_on_chart R k A (ha A hA)))
    rw [hc]
    simp only [groupCost, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, c]
    simp_rw [mul_sub, sum_sub_distrib]
    rw [← sum_mul, R.coefficient_sum, one_mul]
    ring
  rw [hmu] at h
  exact h.comp R.measurePreserving

/-- Only the values and dependence of the marks on the closed logarithmic
chart enter the covariance estimate. -/
theorem covariance_groupCost_le_of_comp (R : Chart κ) (l k : Link 4 R.n)
    (F G : C(R.region → SU2, ℝ))
    (hF : WilsonLocalResponse.DependsOn (R.system.ball 4 l) (F.comp R.groupField))
    (hG : WilsonLocalResponse.DependsOn (R.system.ball 4 k) (G.comp R.groupField))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hFA : ∀ q : R.system.Field, |F (R.groupField q)| ≤ A)
    (hGB : ∀ q : R.system.Field, |G (R.groupField q)| ≤ B) :
    let rate := R.updateRate
    |covariance F G ((groupReference R).tilted (fun u => -groupCost R u))| ≤
      (A*B*Real.exp (rate/2))*Real.exp (-(rate/32)*dist l k) := by
  intro rate
  let _ := R.system.probability
  let f := F.comp R.groupField
  let g := G.comp R.groupField
  have hv (U : C(R.system.Field, ℝ)) {M : ℝ} (hM : ∀ q, |U q| ≤ M) :
      variance U R.system.law ≤ M^2 := by
    have hh := variance_le_sq_of_bounded (μ := R.system.law) (a := -M) (b := M)
      (ae_of_all _ (fun q => abs_le.mp (hM q))) U.continuous.aemeasurable
    rwa [show (M - -M)/2 = M by ring] at hh
  have hmp := measurePreserving_groupCost R
  have hmap := covariance_map (μ := R.system.law) (Z := R.groupField)
    F.continuous.aestronglyMeasurable G.continuous.aestronglyMeasurable hmp.measurable.aemeasurable
  rw [hmp.map_eq] at hmap
  rw [hmap]
  have h := R.covariance_decay l k f g hF hG (sq_nonneg A) (sq_nonneg B) (hv f hFA) (hv g hGB)
  rwa [← mul_pow, Real.sqrt_sq (mul_nonneg hA hB)] at h

/-- The regular spatial estimate for local group observables. -/
theorem covariance_groupCost_le (R : Chart κ) (l k : Link 4 R.n) (F G : C(R.region → SU2, ℝ))
    (hF : WilsonLocalResponse.DependsOn (R.system.ball 4 l) F)
    (hG : WilsonLocalResponse.DependsOn (R.system.ball 4 k) G)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hFA : ∀ q : R.system.Field, |F (R.groupField q)| ≤ A)
    (hGB : ∀ q : R.system.Field, |G (R.groupField q)| ≤ B) :
    let rate := R.updateRate
    |covariance F G ((groupReference R).tilted (fun u => -groupCost R u))| ≤
      (A*B*Real.exp (rate/2))*Real.exp (-(rate/32)*dist l k) := by
  apply covariance_groupCost_le_of_comp R l k F G _ _ hA hB hFA hGB
  · intro x y h
    exact hF (R.groupField x) (R.groupField y)
      (fun i hi => congrArg (fun v : Metric.closedBall (0 : Vector) R.r => expChart v.val) (h i hi))
  · intro x y h
    exact hG (R.groupField x) (R.groupField y)
      (fun i hi => congrArg (fun v : Metric.closedBall (0 : Vector) R.r => expChart v.val) (h i hi))

private theorem collar_singleton_distance {n j : ℕ} (i k : NoiseIndex n j)
    (hk : k ∈ collar n j {i}) : dist (origin n j i) (origin n j k) ≤ 4 := by
  rcases mem_union.mp hk with h | h
  · rw [mem_singleton.mp h]
    simp
  · obtain ⟨p,hp,hkp⟩ := mem_biUnion.mp h
    obtain ⟨v,hv⟩ := (mem_filter.mp hp).2
    have hi : i ∈ SU2WilsonAveragedRegional.factorSupport n j p := by
      simpa only [mem_singleton.mp (mem_inter.mp hv).2] using (mem_inter.mp hv).1
    exact factorSupport_distance n j p i k hi hkp

def boundaryBudget (α P uV : ℝ) : ℝ := 2212*(upperCostFactor α*P+128*uV)

private theorem boundaryBudget_nonneg {α P uV : ℝ} (hα : 0 ≤ α) (hP : 0 ≤ P)
    (huV : 0 ≤ uV) : 0 ≤ boundaryBudget α P uV := by
  unfold boundaryBudget
  positivity [upperCostFactor_pos hα]

private theorem boundaryMark_spec (R : Chart κ) (i : NoiseIndex R.n R.j) (a b : κ)
    (hagree : ∀ q ∉ ({i} : Finset (NoiseIndex R.n R.j)), exteriorGroup R a q = exteriorGroup R b q)
    {P : ℝ} (hP : R.β * R.r^2/2 ≤ P)
    (hξ : ∀ c q, q ∉ R.region → R.β * potential (exteriorGroup R c q) ≤ P) :
    let S := interactingCostMap R.β R.α R.retained R.region (exteriorGroup R b) -
      interactingCostMap R.β R.α R.retained R.region (exteriorGroup R a)
    WilsonLocalResponse.DependsOn (R.system.ball 4 (origin R.n R.j i)) S ∧
      ∀ q : R.system.Field, |S (R.groupField q)| ≤ boundaryBudget R.α P R.bounds.retainedBudget := by
  intro S
  constructor
  · intro x y h
    apply interactingCostMap_sub_depends R.β R.α R.retained R.region {i} _ _ hagree
    intro k hk
    exact h k ((FiniteRangeGibbs.mem_ball _ _ _ _).mpr (collar_singleton_distance i k hk))
  · intro q
    have hβ := R.bounds.coupling_pos
    have hfield (c : κ) (v : NoiseIndex R.n R.j) :
        R.β * potential (Function.updateFinset (exteriorGroup R c) R.region (R.groupField q) v) ≤ P := by
      unfold Function.updateFinset
      split_ifs with hv
      · let z := (q ⟨v,hv⟩).val
        have hz : ‖z‖ ≤ R.r := by
          change ‖(q ⟨v,hv⟩).val‖ ≤ R.system.r
          simpa only [Metric.mem_closedBall, dist_zero_right] using (q ⟨v,hv⟩).property
        have ht : potential (expChart z) ≤ ‖z‖^2/2 := by
          rw [potential_expChart]
          linarith only [Real.one_sub_sq_div_two_le_cos (x := ‖z‖)]
        have hs := pow_le_pow_left₀ (norm_nonneg z) hz 2
        have he : potential (expChart z) ≤ R.r^2/2 := ht.trans (by linarith only [hs])
        change R.β * potential (expChart z) ≤ P
        exact (mul_le_mul_of_nonneg_left he hβ.le).trans (by linarith only [hP])
      · exact hξ c v hv
    have he (v : NoiseIndex R.n R.j) (hv : v ∉ ({i} : Finset (NoiseIndex R.n R.j))) :
        Function.updateFinset (exteriorGroup R b) R.region (R.groupField q) v =
          Function.updateFinset (exteriorGroup R a) R.region (R.groupField q) v := by
      unfold Function.updateFinset
      split_ifs
      · rfl
      · exact (hagree v hv).symm
    have hp : 0 ≤ P := (show 0 ≤ R.β * R.r^2/2 by positivity).trans hP
    have h := abs_interactingCost_sub_le hβ R.width_pos.le hp R.bounds.retainedBudget_nonneg R.retained R.bounds.plaquette_le R.region {i}
      _ _ he (fun v _ => hfield b v) (fun v _ => hfield a v)
    simpa only [S, ContinuousMap.sub_apply, interactingCostMap, ContinuousMap.coe_mk,
      card_singleton, Nat.cast_one, mul_one, boundaryBudget] using h

def rectangleChart (R : Chart (Bool × Bool)) {s t : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) : Chart (Bool × Bool) :=
  { R with
    coefficient := fun k => (if k.1 then s else 1-s)*(if k.2 then t else 1-t)
    coefficient_nonneg := fun k => mul_nonneg (by split_ifs; exacts [hs.1, sub_nonneg.mpr hs.2])
      (by split_ifs; exacts [ht.1, sub_nonneg.mpr ht.2])
    coefficient_sum := by
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
      ring }

/-- For two separated singleton boundary changes, the complete
regular Haar partition satisfies the spatial mixed response bound.
The thermal cost uses only the root budget and its fixed collar size. -/
theorem abs_regionalLogPartition_mixed_decay (R : Chart (Bool × Bool)) (i k : NoiseIndex R.n R.j)
    (hfar : 4 < dist (origin R.n R.j i) (origin R.n R.j k))
    (hxy : ∀ v ∉ ({i} : Finset (NoiseIndex R.n R.j)),
      exteriorGroup R (false,false) v = exteriorGroup R (true,false) v)
    (hzw : ∀ v ∉ ({i} : Finset (NoiseIndex R.n R.j)),
      exteriorGroup R (false,true) v = exteriorGroup R (true,true) v)
    (hxz : ∀ v ∉ ({k} : Finset (NoiseIndex R.n R.j)),
      exteriorGroup R (false,false) v = exteriorGroup R (false,true) v)
    (hyw : ∀ v ∉ ({k} : Finset (NoiseIndex R.n R.j)),
      exteriorGroup R (true,false) v = exteriorGroup R (true,true) v)
    {P : ℝ} (hP : R.β * R.r^2/2 ≤ P)
    (hξ : ∀ c v, v ∉ R.region → R.β * potential (exteriorGroup R c v) ≤ P) :
    let L := regionalLogPartition R.β R.α R.retained R.region (groupReference R)
    let A := boundaryBudget R.α P R.bounds.retainedBudget
    let rate := R.updateRate
    |L (exteriorGroup R (true,true)) + L (exteriorGroup R (false,false)) -
      L (exteriorGroup R (true,false)) - L (exteriorGroup R (false,true))| ≤
        (A^2 * Real.exp (rate/2))*Real.exp (-(rate/32)*dist (origin R.n R.j i) (origin R.n R.j k)) := by
  intro L A rate
  let _ := groupReference_probability R
  let ν := groupReference R
  let W (a : Bool × Bool) := interactingCostMap R.β R.α R.retained R.region (exteriorGroup R a)
  let S := W (true,false) - W (false,false)
  let T := W (false,true) - W (false,false)
  have hn : 0 ≤ A := by
    have hβ := R.bounds.coupling_pos
    have hp : 0 ≤ P := (show 0 ≤ R.β * R.r^2/2 by positivity).trans hP
    exact boundaryBudget_nonneg R.width_pos.le hp R.bounds.retainedBudget_nonneg
  have hsep := disjoint_touching_singletons_of_far i k hfar
  have hrec (u : R.region → SU2) : W (true,true) u + W (false,false) u =
      W (true,false) u + W (false,true) u := by
    have hpatch {E : Finset (NoiseIndex R.n R.j)} {a b : Bool × Bool}
        (h : ∀ v ∉ E, exteriorGroup R a v = exteriorGroup R b v) (v : NoiseIndex R.n R.j) (hv : v ∉ E) :
        Function.updateFinset (exteriorGroup R a) R.region u v =
        Function.updateFinset (exteriorGroup R b) R.region u v := by
      unfold Function.updateFinset
      split_ifs
      · rfl
      · exact h v hv
    exact interactingCost_rectangle R.β R.α R.retained R.region {i} {k} _ _ _ _
      (hpatch hxy) (hpatch hzw) (hpatch hxz) (hpatch hyw) hsep
  apply abs_regionalLogPartition_mixed_le_of_covariance R.β R.α R.retained R.region {i} {k} ν
    _ _ _ _ hxy hzw hxz hyw hsep
  dsimp only
  intro s hs t ht
  let Q := rectangleChart R ⟨hs.1.le,hs.2.le⟩ ⟨ht.1.le,ht.2.le⟩
  let F := affineWeight (W (false,false) + t • T) S s
  have hp (u : R.region → SU2) : 0 < F u := Real.exp_pos _
  have hmeasure : normalizedLaw ν F = (groupReference Q).tilted (fun u => -groupCost Q u) := by
    rw [normalizedLaw_eq_tilted_log ν F hp]
    change ν.tilted _ = ν.tilted _
    congr 1
    funext u
    change Real.log (Real.exp (-((W (false,false) u + t*T u) + s*S u))) = -groupCost Q u
    rw [Real.log_exp]
    have hw : W (true,true) u = W (true,false) u + W (false,true) u - W (false,false) u := by
      linarith only [hrec u]
    have hsum : groupCost Q u =
        (s*t)*W (true,true) u + (s*(1-t))*W (true,false) u +
          (((1-s)*t)*W (false,true) u + ((1-s)*(1-t))*W (false,false) u) := by
      simp only [groupCost, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
      change (∑ a, Q.coefficient a * W a u) = _
      simp only [Q, rectangleChart, Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
    rw [hsum, hw]
    simp only [S, T, ContinuousMap.sub_apply]
    ring
  have ha := boundaryMark_spec Q i (false,false) (true,false) hxy hP hξ
  have hb := boundaryMark_spec Q k (false,false) (false,true) hxz hP hξ
  have hc := covariance_groupCost_le Q (origin R.n R.j k) (origin R.n R.j i) T S
    hb.1 ha.1 hn hn hb.2 ha.2
  rw [← hmeasure] at hc
  change |covariance T S (normalizedLaw ν F)| ≤
    (A*A*Real.exp (rate/2))*Real.exp (-(rate/32)*dist (origin R.n R.j k) (origin R.n R.j i)) at hc
  rw [covariance_normalizedLaw ν F hp T S, dist_comm (origin R.n R.j k), ← pow_two] at hc
  exact hc

private def cornerPatch {X : Type*} [DecidableEq X] (S : Finset X) (i k : X) (b : Bool × Bool) :
    Finset X :=
  (if b.1 then insert i else id) ((if b.2 then insert k else id) S)

private def maskedChart {ι : Type*} [Fintype ι] [Nonempty ι] (R : Chart κ) (a b : κ)
    (mask : ι → Finset (NoiseIndex R.n R.j)) : Chart ι where
  n := R.n
  j := R.j
  α := R.α
  width_pos := R.width_pos
  β := R.β
  retained := R.retained
  bounds := R.bounds
  region := R.region
  r := R.r
  radius_pos := R.radius_pos
  radius_le := R.radius_le
  exterior := fun c v => if v ∈ mask c then R.exterior b v else R.exterior a v
  exterior_le := by
    intro c v hv
    split_ifs
    · exact R.exterior_le b v hv
    · exact R.exterior_le a v hv
  coefficient := fun _ => (Fintype.card ι : ℝ)⁻¹
  coefficient_nonneg := fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)
  coefficient_sum := by
    have h : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ h]

private theorem exteriorGroup_maskedChart {ι : Type*} [Fintype ι] [Nonempty ι] (R : Chart κ) (a b : κ)
    (mask : ι → Finset (NoiseIndex R.n R.j)) (c : ι) :
    exteriorGroup (maskedChart R a b mask) c =
      patchedExterior (mask c) (exteriorGroup R a) (exteriorGroup R b) := by
  funext v
  rw [patchedExterior_apply]
  change expChart (if v ∈ mask c then R.exterior b v else R.exterior a v) = _
  split_ifs <;> rfl

/-- Within the ordered exterior expansion, adding one distant earlier
root changes the singleton increment by the thermal mixed response. -/
theorem abs_exteriorIncrement_change_le (R : Chart κ) (a b : κ)
    (i k : NoiseIndex R.n R.j) (hfar : 4 < dist (origin R.n R.j i) (origin R.n R.j k))
    {P : ℝ} (hP : R.β * R.r^2/2 ≤ P)
    (hξ : ∀ c v, v ∉ R.region → R.β * potential (exteriorGroup R c v) ≤ P)
    (S : Finset (NoiseIndex R.n R.j)) :
    let L := regionalLogPartition R.β R.α R.retained R.region (groupReference R)
    let A := boundaryBudget R.α P R.bounds.retainedBudget
    let rate := R.updateRate
    |exteriorIncrement L (exteriorGroup R a) (exteriorGroup R b) i (insert k S) -
      exteriorIncrement L (exteriorGroup R a) (exteriorGroup R b) i S| ≤
        (A^2 * Real.exp (rate/2))*Real.exp (-(rate/32)*dist (origin R.n R.j i) (origin R.n R.j k)) := by
  intro L A rate
  let Q := maskedChart R a b (cornerPatch S i k)
  let X (W : Finset (NoiseIndex R.n R.j)) :=
    patchedExterior W (exteriorGroup R a) (exteriorGroup R b)
  have he (c : Bool × Bool) :
      exteriorGroup Q c = X (cornerPatch S i k c) := exteriorGroup_maskedChart R a b _ c
  have hxy (v : NoiseIndex R.n R.j) (hv : v ∉ ({i} : Finset (NoiseIndex R.n R.j))) :
      exteriorGroup Q (false,false) v = exteriorGroup Q (true,false) v := by
    simp only [mem_singleton] at hv
    simp only [he, X, cornerPatch, Bool.false_eq_true, ↓reduceIte, id_eq, patchedExterior_apply,
      mem_insert, hv, false_or]
  have hzw (v : NoiseIndex R.n R.j) (hv : v ∉ ({i} : Finset (NoiseIndex R.n R.j))) :
      exteriorGroup Q (false,true) v = exteriorGroup Q (true,true) v := by
    simp only [mem_singleton] at hv
    simp only [he, X, cornerPatch, Bool.false_eq_true, ↓reduceIte, id_eq, patchedExterior_apply,
      mem_insert, hv, false_or]
  have hxz (v : NoiseIndex R.n R.j) (hv : v ∉ ({k} : Finset (NoiseIndex R.n R.j))) :
      exteriorGroup Q (false,false) v = exteriorGroup Q (false,true) v := by
    simp only [mem_singleton] at hv
    simp only [he, X, cornerPatch, Bool.false_eq_true, ↓reduceIte, id_eq, patchedExterior_apply,
      mem_insert, hv, false_or]
  have hyw (v : NoiseIndex R.n R.j) (hv : v ∉ ({k} : Finset (NoiseIndex R.n R.j))) :
      exteriorGroup Q (true,false) v = exteriorGroup Q (true,true) v := by
    simp only [mem_singleton] at hv
    simp only [he, X, cornerPatch, Bool.false_eq_true, ↓reduceIte, id_eq, patchedExterior_apply,
      mem_insert, hv, false_or]
  have htherm (c : Bool × Bool) (v : NoiseIndex R.n R.j) (hv : v ∉ R.region) :
      R.β * potential (exteriorGroup Q c v) ≤ P := by
    simp only [he, X, patchedExterior_apply]
    split_ifs
    · exact hξ b v hv
    · exact hξ a v hv
  have h := abs_regionalLogPartition_mixed_decay Q i k hfar hxy hzw hxz hyw hP htherm
  change |L (exteriorGroup Q (true,true)) + L (exteriorGroup Q (false,false)) -
      L (exteriorGroup Q (true,false)) - L (exteriorGroup Q (false,true))| ≤ _ at h
  simp only [he, cornerPatch, Bool.false_eq_true, ↓reduceIte, id_eq] at h
  rw [show exteriorIncrement L (exteriorGroup R a) (exteriorGroup R b) i (insert k S) -
      exteriorIncrement L (exteriorGroup R a) (exteriorGroup R b) i S =
      L (X (insert i (insert k S))) + L (X S) - L (X (insert i S)) - L (X (insert k S)) by
    simp only [exteriorIncrement, X]
    ring]
  exact h

private theorem card_earlierBall (R : Chart κ) {m : ℕ} (e : Fin m ↪ NoiseIndex R.n R.j)
    (a : Fin m) (s : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ((earlierBall e a s).card : ℝ) ≤ volumeFactor ε R.j * Real.exp (ε*s) := by
  let I : Finset (NoiseIndex R.n R.j) := univ
  let incl : NoiseIndex R.n R.j ↪ I := ⟨fun i => ⟨i,mem_univ _⟩, fun _ _ h => congrArg Subtype.val h⟩
  have hsub : (earlierBall e a s).map incl ⊆ rootBall I (origin R.n R.j (e a)) (s:ℝ) := by
    intro i hi
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hi
    exact (mem_rootBall I _ _ _).mpr (mem_filter.mp hv).2
  have hc := card_le_card hsub
  rw [card_map] at hc
  exact (by exact_mod_cast hc : ((earlierBall e a s).card : ℝ) ≤ _).trans
    (card_rootBall_le I hε _ _)

private theorem shell_envelope {η rate A M : ℝ} (s : ℕ) :
    (M*Real.exp ((η/8)*((s+1:ℕ):ℝ)))*(A*Real.exp (rate/2)*Real.exp (-η*s)) =
      A*Real.exp (rate/2+η)*M*Real.exp (-(7*η/8)*((s+1:ℕ):ℝ)) := by
  have hex : Real.exp ((η/8)*((s+1:ℕ):ℝ)) * Real.exp (rate/2) * Real.exp (-η*s) =
      Real.exp (rate/2+η) * Real.exp (-(7*η/8)*((s+1:ℕ):ℝ)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    push_cast
    ring
  calc
    _ = A * M * (Real.exp ((η/8)*((s+1:ℕ):ℝ)) * Real.exp (rate/2) * Real.exp (-η*s)) := by ring
    _ = _ := by rw [hex]; ring

/-- Sum the mixed response over the actual newly inserted roots.
The resulting far-shell bound has one spatial decay factor after
the uniform volume count. -/
theorem abs_shellIncrement_far_le (R : Chart κ) (b₀ b₁ : κ) {m : ℕ} (e : Fin m ↪ NoiseIndex R.n R.j)
    (a : Fin m) (s : ℕ) (hs : 4 ≤ s)
    {P : ℝ} (hP : R.β * R.r^2/2 ≤ P)
    (hξ : ∀ c v, v ∉ R.region → R.β * potential (exteriorGroup R c v) ≤ P) :
    let L := regionalLogPartition R.β R.α R.retained R.region (groupReference R)
    let A := boundaryBudget R.α P R.bounds.retainedBudget
    let rate := R.updateRate
    let η := rate/32
    |shellIncrement L e (exteriorGroup R b₀) (exteriorGroup R b₁) a (s+1)| ≤
      A^2 * Real.exp (rate/2+η) * volumeFactor (η/8) R.j *
        Real.exp (-(7*η/8)*((s+1:ℕ):ℝ)) := by
  intro L A rate η
  let S := earlierBall e a s
  let U := earlierBall e a (s+1)
  let Δ := U \ S
  let J (T : Finset (NoiseIndex R.n R.j)) :=
    exteriorIncrement L (exteriorGroup R b₀) (exteriorGroup R b₁) (e a) T
  let K := A^2 * Real.exp (rate/2) * Real.exp (-η*s)
  have hη : 0 < η := div_pos (R.updateRate_pos) (by norm_num)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hdist (i : NoiseIndex R.n R.j) (hi : i ∈ Δ) :
      (s:ℝ) < dist (origin R.n R.j (e a)) (origin R.n R.j i) := by
    obtain ⟨hU,hS⟩ := mem_sdiff.mp hi
    exact lt_of_not_ge (fun hd => hS (mem_filter.mpr ⟨(mem_filter.mp hU).1,hd⟩))
  have hstep (T : Finset (NoiseIndex R.n R.j)) (k : NoiseIndex R.n R.j) (hk : k ∈ Δ) :
      |J (insert k T) - J T| ≤ K := by
    have hd := hdist k hk
    have hfar : 4 < dist (origin R.n R.j (e a)) (origin R.n R.j k) :=
      lt_of_le_of_lt (by exact_mod_cast hs) hd
    have h := abs_exteriorIncrement_change_le R b₀ b₁ (e a) k hfar hP hξ T
    apply h.trans
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
    exact mul_le_mul_of_nonpos_left hd.le (neg_nonpos.mpr hη.le)
  have he : S ∪ Δ = U := by rw [union_comm, sdiff_union_of_subset (earlierBall_mono e a (Nat.le_succ s))]
  have hshell := abs_insertions_le J S Δ K hstep
  rw [he] at hshell
  have hc : (Δ.card : ℝ) ≤ volumeFactor (η/8) R.j * Real.exp ((η/8)*((s+1:ℕ):ℝ)) :=
    (by exact_mod_cast card_le_card sdiff_subset : (Δ.card : ℝ) ≤ (U.card : ℝ)).trans
      (card_earlierBall R e a (s+1) (div_pos hη (by norm_num)))
  apply hshell.trans
  apply (mul_le_mul_of_nonneg_right hc hK).trans
  exact le_of_eq (shell_envelope s)

/-- The exact regular factor has this shell envelope at every radius.
The first term pays the contact shells. The second term uses the spatial
covariance and the torus shell count. For a thermal cap, the amplitude
has no explicit power of the inverse coupling. -/
def thermalShellBound (α : ℝ) (j : ℕ) (rate P uV : ℝ) (s : ℕ) : ℝ :=
  let η := rate/32
  let A := boundaryBudget α P uV
  (2*A*Real.exp (4*η) + A^2*Real.exp (rate/2+η)*volumeFactor (η/8) j) *
    Real.exp (-(7*η/8)*s)

theorem abs_shellIncrement_le (R : Chart κ) (b₀ b₁ : κ) {m : ℕ}
    (e : Fin m ↪ NoiseIndex R.n R.j) (a : Fin m) (s : ℕ)
    {P : ℝ} (hP : R.β * R.r^2/2 ≤ P)
    (hξ : ∀ c v, v ∉ R.region → R.β * potential (exteriorGroup R c v) ≤ P) :
    |shellIncrement (regionalLogPartition R.β R.α R.retained R.region (groupReference R))
      e (exteriorGroup R b₀) (exteriorGroup R b₁) a s| ≤ thermalShellBound R.α R.j R.updateRate P R.bounds.retainedBudget s := by
  let rate := R.updateRate
  let η := rate/32
  let A := boundaryBudget R.α P R.bounds.retainedBudget
  let B := A^2*Real.exp (rate/2+η)*volumeFactor (η/8) R.j
  have hβ := R.bounds.coupling_pos
  have hη : 0 < η := div_pos (R.updateRate_pos) (by norm_num)
  have hp : 0 ≤ P := (show 0 ≤ R.β * R.r^2/2 by positivity).trans hP
  have hA : 0 ≤ A :=
    boundaryBudget_nonneg R.width_pos.le hp R.bounds.retainedBudget_nonneg
  have hB : 0 ≤ B := by
    dsimp only [B]
    exact mul_nonneg (by positivity) (volumeFactor_nonneg (div_pos hη (by norm_num)) R.j)
  change _ ≤ (2*A*Real.exp (4*η) + B)*Real.exp (-(7*η/8)*s)
  by_cases hs : s ≤ 4
  · let _ := smallHaar_probability R.radius_pos R.radius_le_pi
    have hv : ∀ᵐ v ∂smallHaar R.r, R.β * potential v ≤ P := by
      apply _root_.ProbabilityTheory.ae_cond_of_forall_mem (measurableSet_chartBall R.radius_le_pi)
      intro v hv
      rw [chartBall_eq_potential_lt R.radius_pos R.radius_le_pi] at hv
      have hv' : potential v < 1 - Real.cos R.r := hv
      have hc : 1 - Real.cos R.r ≤ R.r^2/2 := by
        linarith only [Real.one_sub_sq_div_two_le_cos (x:=R.r)]
      have hm := mul_le_mul_of_nonneg_left (hv'.le.trans hc) hβ.le
      linarith only [hm,hP]
    let ν := groupReference R
    let _ : IsProbabilityMeasure ν := groupReference_probability R
    have hν : ∀ᵐ u ∂ν, ∀ i : R.region, i.val ∈ collar R.n R.j {e a} →
        R.β * potential (u i) ≤ P := by
      apply ae_all_iff.mpr
      intro i
      filter_upwards [(measurePreserving_eval (fun _ : R.region => smallHaar R.r) i).quasiMeasurePreserving.ae hv]
        with u hu _
      exact hu
    have h := abs_regional_shellIncrement_le hβ R.width_pos.le hp R.bounds.retainedBudget_nonneg
      R.retained R.bounds.plaquette_le R.region ν e (exteriorGroup R b₀) (exteriorGroup R b₁) a
      (fun i _ hi => hξ b₀ i hi) (fun i _ hi => hξ b₁ i hi) hν s
    have hn : (if s = 0 then (2212 : ℝ) else 4424) * (upperCostFactor R.α * P + 128 * R.bounds.retainedBudget) ≤ 2*A := by
      dsimp only [A, boundaryBudget]
      have hcost : 0 ≤ upperCostFactor R.α * P + 128 * R.bounds.retainedBudget := by
        positivity [upperCostFactor_pos R.width_pos.le, R.bounds.retainedBudget_nonneg]
      split_ifs <;> linarith only [hcost]
    apply (h.trans hn).trans
    have hs' : (s:ℝ) ≤ 4 := by exact_mod_cast hs
    have he : 1 ≤ Real.exp (4*η + (-(7*η/8)*s)) :=
      Real.one_le_exp_iff.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hs' hη.le, hη.le])
    calc
      2*A = 2*A*1 := by ring
      _ ≤ 2*A*Real.exp (4*η + (-(7*η/8)*s)) := mul_le_mul_of_nonneg_left he (by positivity)
      _ ≤ _ := by
        rw [Real.exp_add, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) (Real.exp_nonneg _)
  · obtain ⟨t,rfl⟩ : ∃ t, s = t+1 := ⟨s-1, by omega⟩
    have h := abs_shellIncrement_far_le R b₀ b₁ e a t (by omega) hP hξ
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (Real.exp_nonneg _))

/-- The two exact regular shell increments admit the positive split
with a common thermal envelope and the same paired factor. -/
theorem thermal_shellActivation_spec (R : Chart κ) (b₀ b₁ b₂ : κ) {m : ℕ}
    (e : Fin m ↪ NoiseIndex R.n R.j) (a : Fin m) (s : ℕ)
    {P : ℝ} (hP : R.β * R.r^2/2 ≤ P)
    (hξ : ∀ c v, v ∉ R.region → R.β * potential (exteriorGroup R c v) ≤ P) :
    let L := regionalLogPartition R.β R.α R.retained R.region (groupReference R)
    let X := exteriorGroup R
    let B := thermalShellBound R.α R.j R.updateRate P R.bounds.retainedBudget s
    let q := shellActivation L e (X b₀) a s B (X b₁, X b₂)
    let J := shellIncrement L e (X b₀) (X b₁) a s + shellIncrement L e (X b₀) (X b₂) a s
    q ∈ Set.Icc 0 1 ∧ q ≤ 4*B ∧ Real.exp J * q + Real.exp (-(2*B)) = Real.exp J := by
  intro L X B q J
  exact shellActivation_spec L e (X b₀) a s B (X b₁, X b₂)
    (abs_shellIncrement_le R b₀ b₁ e a s hP hξ) (abs_shellIncrement_le R b₀ b₂ e a s hP hξ)

/-- Coefficient of the path activation envelope when the cap and
retention costs are bounded by `β * P₀` and `β * u₀`. -/
def pathFlagBudget (α : ℝ) (j : ℕ) (rate P₀ u₀ : ℝ) : ℝ :=
  let η := rate/32
  let A := boundaryBudget α P₀ u₀
  2*A*Real.exp (4*η)/volumeFactor (η/8) j + A^2*Real.exp (rate/2+η)

theorem pathFlagBudget_nonneg {α rate P₀ u₀ : ℝ} (j : ℕ) (hα : 0 ≤ α)
    (hrate : 0 < rate) (hP₀ : 0 ≤ P₀) (hu₀ : 0 ≤ u₀) :
    0 ≤ pathFlagBudget α j rate P₀ u₀ := by
  unfold pathFlagBudget
  positivity [boundaryBudget_nonneg hα hP₀ hu₀, volumeFactor_pos (by positivity : 0 < rate/32/8) j]

theorem thermal_shellActivation_le_flagBound (R : Chart κ) (b₀ b₁ b₂ : κ) {m : ℕ}
    (e : Fin m ↪ NoiseIndex R.n R.j) (a : Fin m) (s : ℕ)
    {P P₀ u₀ : ℝ} (hβ : 1 ≤ R.β) (hP : R.β * R.r^2/2 ≤ P)
    (hP₀ : 0 ≤ P₀) (hu₀ : 0 ≤ u₀) (hPscale : P ≤ R.β*P₀)
    (huVscale : R.bounds.retainedBudget ≤ R.β*u₀)
    (hξ : ∀ c v, v ∉ R.region → R.β * potential (exteriorGroup R c v) ≤ P) :
    let L := regionalLogPartition R.β R.α R.retained R.region (groupReference R)
    let X := exteriorGroup R
    let B := thermalShellBound R.α R.j R.updateRate P R.bounds.retainedBudget s
    let K := pathFlagBudget R.α R.j R.updateRate P₀ u₀
    shellActivation L e (X b₀) a s B (X b₁, X b₂) ≤
      flagBound (R.updateRate/32) R.β K R.j s := by
  intro L X B K
  refine (thermal_shellActivation_spec R b₀ b₁ b₂ e a s hP hξ).2.1.trans ?_
  let η := R.updateRate/32
  let M := volumeFactor (η/8) R.j
  let A := boundaryBudget R.α P R.bounds.retainedBudget
  let A₀ := boundaryBudget R.α P₀ u₀
  have hβ0 := R.bounds.coupling_pos
  have hη : 0 < η := div_pos R.updateRate_pos (by norm_num)
  have hM : 0 < M := volumeFactor_pos (div_pos hη (by norm_num)) R.j
  have hp : 0 ≤ P := (show 0 ≤ R.β*R.r^2/2 by positivity).trans hP
  have hA : 0 ≤ A := boundaryBudget_nonneg R.width_pos.le hp R.bounds.retainedBudget_nonneg
  have hA₀ : 0 ≤ A₀ := boundaryBudget_nonneg R.width_pos.le hP₀ hu₀
  have ha : A ≤ R.β*A₀ := by
    dsimp only [A,A₀,boundaryBudget]
    have h := mul_le_mul_of_nonneg_left hPscale (upperCostFactor_pos R.width_pos.le).le
    linarith only [h,huVscale]
  have hβ2 : R.β ≤ R.β^2 := by
    simpa only [pow_two,one_mul] using mul_le_mul_of_nonneg_right hβ hβ0.le
  have ha' : A ≤ R.β^2*A₀ := ha.trans (mul_le_mul_of_nonneg_right hβ2 hA₀)
  have hsq := pow_le_pow_left₀ hA ha 2
  have hK : K*M = 2*A₀*Real.exp (4*η) + A₀^2*Real.exp (R.updateRate/2+η)*M := by
    change (2*A₀*Real.exp (4*η)/M + A₀^2*Real.exp (R.updateRate/2+η))*M = _
    rw [add_mul, div_mul_cancel₀ _ hM.ne']
  change 4*((2*A*Real.exp (4*η) + A^2*Real.exp (R.updateRate/2+η)*M)*
      Real.exp (-(7*η/8)*s)) ≤ 4*R.β^2*K*M*Real.exp (-(7*η/8)*s)
  have he : 4*R.β^2*K*M = 4*(R.β^2*(K*M)) := by ring
  rw [he,hK]
  rw [← mul_assoc (4:ℝ) (2*A*Real.exp (4*η) + A^2*Real.exp (R.updateRate/2+η)*M)
    (Real.exp (-(7*η/8)*s))]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
  have hlin := mul_le_mul_of_nonneg_right ha' (Real.exp_nonneg (4*η))
  have hquad := mul_le_mul_of_nonneg_right hsq
    (mul_nonneg (Real.exp_nonneg (R.updateRate/2+η)) hM.le)
  nlinarith only [hlin,hquad]

/-- Replacing exterior data off the interacting collar leaves every
increment of a collar-supported partition unchanged. -/
theorem shellIncrement_eq_of_collar {n j : ℕ} (D : Finset (NoiseIndex n j))
    (L : NoiseConfig n j → ℝ)
    (hL : ∀ x y, (∀ i ∈ collar n j D, i ∉ D → x i = y i) → L x = L y)
    {m : ℕ} (e : Fin m ↪ NoiseIndex n j) (a : Fin m) (s : ℕ)
    {ξ ζ x y : NoiseConfig n j}
    (hξ : ∀ i ∈ collar n j D, i ∉ D → ξ i = ζ i)
    (hx : ∀ i ∈ collar n j D, i ∉ D → x i = y i) :
    shellIncrement L e ξ x a s = shellIncrement L e ζ y a s := by
  have hpatch (S : Finset (NoiseIndex n j)) :
      L (patchedExterior S ξ x) = L (patchedExterior S ζ y) := by
    apply hL
    intro i hi hD
    rw [patchedExterior_apply, patchedExterior_apply]
    split_ifs
    · exact hx i hi hD
    · exact hξ i hi hD
  have hinc (S : Finset (NoiseIndex n j)) :
      exteriorIncrement L ξ x (e a) S = exteriorIncrement L ζ y (e a) S := by
    simp only [exteriorIncrement, hpatch]
  cases s <;> simp only [shellIncrement, hinc]

private theorem retainedPlaquette_projected_anchor (n : ℕ) :
    ∀ j (p : Plaquette 4 (scaleIndex n j)),
      ((retainedPlaquette n j p).1, (0 : Fin 4)) = projectLink n j (p.1, 0) := by
  intro j
  induction j with
  | zero => intro p; rfl
  | succ j ih => intro p; exact ih (lowerSite p.1, p.2)

theorem retainedPlaquette_dist_le_of_fineSupport (n j : ℕ)
    (p : Plaquette 4 (scaleIndex n (j+1))) (i : NoiseIndex n j) (hi : i ∈ fineSupport n j p) :
    dist (origin n j i) ((retainedPlaquette n (j+1) p).1, (0 : Fin 4)) ≤ 2 := by
  rw [retainedPlaquette_projected_anchor]
  exact factorSupport_anchor_distance n j (.inl p) i hi

/-- The regional erased cost only charges retained plaquettes within
two projected steps of a changed root. -/
theorem referenceDebit_le_in_retained_neighborhood (n j : ℕ) (V : Field n)
    (D : Finset (NoiseIndex n j)) {ε : ℝ} (hε : 0 ≤ ε)
    (hV : ∀ p : Plaquette 4 n, (∃ i ∈ D, dist (origin n j i) (p.1,0) ≤ 2) →
      plaquetteAction p V ≤ ε) : referenceDebit n j V D ≤ 64*ε*D.card := by
  apply referenceDebit_le_of_retained n j V D hε
  rintro p ⟨i,hi,hip⟩
  exact hV _ ⟨i,hi,retainedPlaquette_dist_le_of_fineSupport n j p i hip⟩

private theorem referenceFamily_chord_le_on_region (n j : ℕ) (V : Field n)
    (D : Finset (NoiseIndex n j)) {θ : ℝ}
    (hV : ∀ p : Plaquette 4 n, (∃ i ∈ D, dist (origin n j i) (p.1,0) ≤ 2) →
      ‖quaternion (holonomy (fun i => V (linkAt p i))) - 1‖ ≤ θ)
    (p : Plaquette 4 (scaleIndex n (j+1))) (hp : ∃ i ∈ D, i ∈ fineSupport n j p) :
    ‖quaternion (holonomy (fun i => referenceFamily n V (j+1) (linkAt p i))) - 1‖ ≤ θ := by
  obtain ⟨i,hi,hip⟩ := hp
  have hc := hV (retainedPlaquette n (j+1) p)
    ⟨i,hi,retainedPlaquette_dist_le_of_fineSupport n j p i hip⟩
  apply le_trans _ hc
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_quaternion_sub_one_sq, norm_quaternion_sub_one_sq]
  have hh := referenceFamily_action_le_retainedPlaquette n V (j+1) p
  simp only [plaquetteAction_apply] at hh
  exact mul_le_mul_of_nonneg_left hh (by norm_num)

/-- The exact zero-source cap cost has a stationary minimum inside half
the cap. Only retained faces within two projected steps and pins on the
interacting collar enter the smallness hypotheses. -/
theorem exists_regionalCap_stationary_center {n j : ℕ} {β α r θV θP : ℝ}
    (hα : 0 < α) (hα8 : α ≤ 8) (hβ : 1 ≤ β)
    (hthermal : 4*(4194304+64*Real.exp 2)/curvedHessianRate α j ≤ β)
    (hr : 0 < r) (hrbound : 3*r ≤ curvedRegularRadius α j)
    (hθV : 0 ≤ θV) (hθV' : θV ≤ curvedHessianRate α j/1728)
    (hθP : 0 ≤ θP) (hθP' : θP ≤ r)
    (hmargin : centerDisplacementBound α j θV θP ≤ r/2)
    (V : Field n) (D : Finset (NoiseIndex n j))
    (hV : ∀ p : Plaquette 4 n, (∃ i ∈ D, dist (origin n j i) (p.1,0) ≤ 2) →
      ‖quaternion (holonomy (fun i => V (linkAt p i))) - 1‖ ≤ θV)
    (X : NoiseConfig n j)
    (hX : ∀ i ∈ collar n j D, i ∉ D → X i ∈ chartBall θP) :
    let H := fun A : D → Vector =>
      interactingCostMap β α V D X (fun i => expChart (A i)) - Real.log (productJacobian A)
    ∃ B : D → Vector, (∀ i, ‖B i‖ ≤ centerDisplacementBound α j θV θP) ∧
      IsMinOn H (Metric.closedBall 0 r) B ∧ HasFDerivAt H (0 : (D → Vector) →L[ℝ] ℝ) B := by
  intro H
  have hr' : r ≤ curvedRegularRadius α j := by linarith
  have hrπ : r < Real.pi := by
    have hb := hr'.trans (curvedRegularRadius_le α j)
    linarith only [hb, Real.pi_gt_three]
  let z (i : NoiseIndex n j) : Vector := if i ∈ collar n j D \ D then logChart (X i) else 0
  have hz (i : NoiseIndex n j) : ‖z i‖ ≤ θP := by
    unfold z
    split_ifs with hi
    · exact (norm_logChart_lt_of_mem_chartBall (hθP'.trans hrπ.le)
        (hX i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2)).le
    · simpa only [norm_zero] using hθP
  have hfaces := referenceFamily_chord_le_on_region n j V D hV
  have hβ0 : 0 ≤ β := (by norm_num : (0 : ℝ) ≤ 1).trans hβ
  let bounds := HistoryBoundsOn.curved hα hα8 hβ hthermal V D
    (fun p _ hp => (hfaces p hp).trans hθV') (budget := 2*β) (by positivity) (fun p => by
      rw [plaquetteAction_apply]
      exact (mul_le_mul_of_nonneg_left (potential_bounds _).2 hβ0).trans_eq (mul_comm β 2))
  let R : Chart Unit :=
    { n := n, j := j, α := α, width_pos := hα, β := β, retained := V,
      region := D, bounds := bounds, r := r, radius_pos := hr, radius_le := hrbound,
      exterior := fun _ => z,
      exterior_le := fun _ i _ => (hz i).trans (hθP'.trans hr'),
      coefficient := fun _ => 1, coefficient_nonneg := fun _ => zero_le_one,
      coefficient_sum := by simp }
  have hcollar (i : NoiseIndex n j) (hi : i ∈ collar n j D) (hD : i ∉ D) :
      exteriorGroup R () i = X i := by
    obtain ⟨v,hv,hvX⟩ := hX i hi hD
    have hv' : ‖v‖ < θP := by simpa only [Metric.mem_ball,dist_zero_right] using hv
    have he : expChart (logChart (X i)) = X i := by
      rw [← hvX, logChart_expChart (hv'.trans_le (hθP'.trans hrπ.le))]
    simpa only [exteriorGroup, R, z, ite_eq_left (mem_sdiff.mpr ⟨hi,hD⟩)] using he
  have hcompare (A : D → Vector) (hA : A ∈ Metric.closedBall 0 r) :
      R.component () A = H A + exteriorOffset R () := by
    have hnorm : ‖A‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_zero_right] using hA
    have hcost := component_eq_on_chart R () A
      (fun i => (norm_le_pi_norm A i).trans_lt (hnorm.trans_lt hrπ))
    have hw := congrArg (fun w : C(D → SU2,ℝ) => w (fun i => expChart (A i)))
      (interactingWeight_eq_of_collar β α V D (exteriorGroup R ()) X hcollar)
    simp only [interactingWeight_apply] at hw
    have he : interactingCostMap β α V D (exteriorGroup R ()) (fun i => expChart (A i)) =
        interactingCostMap β α V D X (fun i => expChart (A i)) :=
      neg_injective (Real.exp_injective hw)
    rw [he] at hcost
    exact (by dsimp only [H]; linarith only [hcost])
  obtain ⟨B,hB,hmin,hstat⟩ := exists_pinned_stationary_center_on_support n j hα hα8 hβ hthermal
    hr hr' hθV hθV' hθP hθP' hmargin V D hfaces z (fun i _ => hz i)
  have hBnorm : ‖B‖ < r :=
    ((pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ r/2)).mpr
      (fun i => (hB i).trans hmargin)).trans_lt (by linarith)
  have hBmem : B ∈ Metric.closedBall 0 r := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hBnorm.le
  refine ⟨B,hB,?_,?_⟩
  · intro A hA
    have hm : R.component () B ≤ R.component () A := hmin hA
    rw [hcompare B hBmem, hcompare A hA] at hm
    exact le_of_add_le_add_right hm
  · have hfull := norm_freezeCoordinates_le D z B hr.le hBnorm.le
      (fun i _ => (hz i).trans hθP')
    have hdiff := ((contDiffAt_logHamiltonian n j β α V (freezeCoordinates D z B) hr.le
      (hr'.trans (curvedRegularRadius_le α j)) (fun i => (norm_le_pi_norm _ i).trans hfull)).comp B
      (contDiff_freezeCoordinates D z).contDiffAt).differentiableAt (by norm_num)
    have hderiv : HasFDerivAt (R.component ()) (0 : (D → Vector) →L[ℝ] ℝ) B := by
      rw [← hstat]
      exact hdiff.hasFDerivAt
    have heq : H =ᶠ[𝓝 B] fun A => R.component () A - exteriorOffset R () := by
      have hball : Metric.closedBall (0 : D → Vector) r ∈ 𝓝 B :=
        mem_of_superset (Metric.isOpen_ball.mem_nhds (by simpa only [Metric.mem_ball,dist_zero_right]
          using hBnorm)) Metric.ball_subset_closedBall
      filter_upwards [hball] with A hA
      rw [hcompare A hA, add_sub_cancel_right]
    exact (hderiv.sub_const (exteriorOffset R ())).congr_of_eventuallyEq heq

/-- Positive shell splits of the actual regular-cap integral with local
curvature, including the original exterior profiles. The smallness
assumptions are confined to retained faces near `D` and to its
interacting collar. Away from the collar all three profiles are arbitrary. -/
theorem curved_shellActivation_on_collar {n j : ℕ} {β α r : ℝ}
    (hα : 0 < α) (hα8 : α ≤ 8) (hβ : 1 ≤ β)
    (hthermal : 4*(4194304+64*Real.exp 2)/curvedHessianRate α j ≤ β)
    (hr : 0 < r) (hrbound : 3*r ≤ curvedRegularRadius α j)
    (V : Field n) (D : Finset (NoiseIndex n j))
    (hV : ∀ p : Plaquette 4 n, (∃ i ∈ D, dist (origin n j i) (p.1,0) ≤ 2) →
      ‖quaternion (holonomy (fun i => V (linkAt p i))) - 1‖ ≤ curvedHessianRate α j/1728)
    (X : κ → NoiseConfig n j)
    (hX : ∀ c i, i ∈ collar n j D → i ∉ D → X c i ∈ chartBall r)
    (b₀ b₁ b₂ : κ) {m : ℕ} (e : Fin m ↪ NoiseIndex n j) (a : Fin m) (s : ℕ) :
    let rate := 1/(4096*(3+2*rowBudget/(curvedHessianRate α j/2))^12)
    let L := regionalLogPartition β α V D (Measure.pi (fun _ : D => smallHaar r))
    let B := thermalShellBound α j rate (β*r^2/2) (2*β) s
    let q := shellActivation L e (X b₀) a s B (X b₁, X b₂)
    let J := shellIncrement L e (X b₀) (X b₁) a s + shellIncrement L e (X b₀) (X b₂) a s
    q ∈ Set.Icc 0 1 ∧ Real.exp J * q + Real.exp (-(2*B)) = Real.exp J ∧
      q ≤ flagBound (rate/32) β (pathFlagBudget α j rate (r^2/2) 2) j s := by
  classical
  intro rate L B q J
  have hβ0 : 0 ≤ β := (by norm_num : (0 : ℝ) ≤ 1).trans hβ
  have hrπ : r ≤ Real.pi := by
    have h := hrbound.trans (curvedRegularRadius_le α j)
    linarith only [h, hr, Real.two_le_pi]
  have hInherited (p : Plaquette 4 (scaleIndex n (j+1))) (_ : p ∉ fluctuationPlaquettes n j)
      (hp : ∃ i ∈ D, i ∈ fineSupport n j p) :
      ‖quaternion (holonomy (fun i => referenceFamily n V (j+1) (linkAt p i))) - 1‖ ≤
        curvedHessianRate α j/1728 := referenceFamily_chord_le_on_region n j V D hV p hp
  let bounds := HistoryBoundsOn.curved hα hα8 hβ hthermal V D hInherited
    (budget := 2*β) (by positivity) (fun p => by
      rw [plaquetteAction_apply]
      exact (mul_le_mul_of_nonneg_left (potential_bounds _).2 hβ0).trans_eq (mul_comm β 2))
  let extLog (c : κ) (i : NoiseIndex n j) : Vector :=
    if i ∈ collar n j D \ D then logChart (X c i) else 0
  have hlog (c : κ) (i : NoiseIndex n j) : ‖extLog c i‖ ≤ r := by
    unfold extLog
    split_ifs with hi
    · exact (norm_logChart_lt_of_mem_chartBall hrπ (hX c i (mem_sdiff.mp hi).1
        (mem_sdiff.mp hi).2)).le
    · simpa only [norm_zero] using hr.le
  let R : Chart κ :=
    { n := n, j := j, α := α, width_pos := hα, β := β, retained := V,
      region := D, bounds := bounds, r := r, radius_pos := hr, radius_le := hrbound,
      exterior := extLog,
      exterior_le := fun c i _ => (hlog c i).trans (by
        change r ≤ curvedRegularRadius α j
        linarith only [hr, hrbound]),
      coefficient := fun c => if c = b₀ then 1 else 0,
      coefficient_nonneg := fun c => by split_ifs <;> norm_num,
      coefficient_sum := by simp }
  have hX' (c : κ) (i : NoiseIndex n j) (hi : i ∈ collar n j D) (hD : i ∉ D) :
      exteriorGroup R c i = X c i := by
    have hx := hX c i hi hD
    have he : expChart (logChart (X c i)) = X c i := by
      obtain ⟨v,hv,hvX⟩ := hx
      have hv' : ‖v‖ < r := by simpa only [Metric.mem_ball,dist_zero_right] using hv
      rw [← hvX, logChart_expChart (hv'.trans_le hrπ)]
    simpa only [exteriorGroup, R, extLog, ite_eq_left (mem_sdiff.mpr ⟨hi,hD⟩)] using he
  have hterm (c : κ) (i : NoiseIndex n j) (_ : i ∉ R.region) :
      R.β * potential (exteriorGroup R c i) ≤ β*r^2/2 := by
    change β * potential (expChart (extLog c i)) ≤ β*r^2/2
    have hp : potential (expChart (extLog c i)) ≤ r^2/2 := by
      rw [potential_expChart]
      have hcos := Real.one_sub_sq_div_two_le_cos (x := ‖extLog c i‖)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (hlog c i) 2
      linarith only [hcos, hsq]
    exact (mul_le_mul_of_nonneg_left hp hβ0).trans_eq (by ring)
  have hL (x y : NoiseConfig n j) (h : ∀ i ∈ collar n j D, i ∉ D → x i = y i) : L x = L y := by
    simp only [L, regionalLogPartition, interactingWeight_eq_of_collar β α V D x y h]
  have hinc (c : κ) : shellIncrement L e (X b₀) (X c) a s =
      shellIncrement L e (exteriorGroup R b₀) (exteriorGroup R c) a s :=
    shellIncrement_eq_of_collar D L hL e a s (fun i hi hD => (hX' b₀ i hi hD).symm)
      (fun i hi hD => (hX' c i hi hD).symm)
  have hq : q = shellActivation L e (exteriorGroup R b₀) a s B
      (exteriorGroup R b₁, exteriorGroup R b₂) := by
    dsimp only [q, shellActivation]
    rw [hinc b₁, hinc b₂]
  have hJ : J = shellIncrement L e (exteriorGroup R b₀) (exteriorGroup R b₁) a s +
      shellIncrement L e (exteriorGroup R b₀) (exteriorGroup R b₂) a s := by
    dsimp only [J]
    rw [hinc b₁, hinc b₂]
  have hs := thermal_shellActivation_spec R b₀ b₁ b₂ e a s
    (P := β*r^2/2) le_rfl hterm
  have hb := thermal_shellActivation_le_flagBound R b₀ b₁ b₂ e a s hβ
    (P := β*r^2/2) (P₀ := r^2/2) (u₀ := 2) le_rfl (by positivity) (by norm_num)
    (le_of_eq (by ring)) (le_of_eq (mul_comm 2 β)) hterm
  rw [hq, hJ]
  exact ⟨hs.1, hs.2.2, hb⟩

private theorem groupField_closedEmbedding (R : Chart κ) :
    Topology.IsClosedEmbedding R.groupField := by
  apply R.groupField.continuous.isClosedEmbedding
  intro x y h
  funext i
  apply Subtype.ext
  have hr : R.r < Real.pi := by
    have hb := R.radius_le.trans R.bounds.radius_le
    linarith only [hb, R.radius_pos, Real.pi_gt_three]
  have hnorm (q : R.system.Field) : ‖(q i).val‖ < Real.pi := by
    apply lt_of_le_of_lt _ hr
    change ‖(q i).val‖ ≤ R.system.r
    simpa only [Metric.mem_closedBall, dist_zero_right] using (q i).property
  have he := congrArg logChart (congrFun h i)
  change logChart (expChart (x i).val) = logChart (expChart (y i).val) at he
  simpa only [logChart_expChart (hnorm x), logChart_expChart (hnorm y)] using he

private def lineChart (R : Chart Bool) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : Chart Bool :=
  { R with
    coefficient := fun b => if b then t else 1-t
    coefficient_nonneg := fun b => by split_ifs; exacts [ht.1, sub_nonneg.mpr ht.2]
    coefficient_sum := by simp }

private theorem normalizedLaw_affine_eq (R : Chart Bool) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    let W b := interactingCostMap R.β R.α R.retained R.region (exteriorGroup R b)
    normalizedLaw (groupReference R) (affineWeight (W false) (W true - W false) t) =
      (groupReference (lineChart R ht)).tilted (fun u => -groupCost (lineChart R ht) u) := by
  intro W
  rw [normalizedLaw_eq_tilted_log _ _ (fun u => Real.exp_pos _)]
  change (groupReference R).tilted _ = (groupReference R).tilted _
  congr 1
  funext u
  change Real.log (Real.exp (-(W false u + t*(W true u-W false u)))) = _
  rw [Real.log_exp]
  simp only [groupCost, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
  change -(W false u + t*(W true u-W false u)) =
    -(∑ b, (lineChart R ht).coefficient b * W b u)
  simp only [Fintype.sum_bool, lineChart, Bool.false_eq_true, ↓reduceIte]
  ring

private theorem regionLaw_eq_interactingTilt (R : Chart κ) (ξ : NoiseConfig R.n R.j) :
    regionLaw R.n R.j R.β R.α (smallHaar R.r) R.retained R.region ξ =
      (groupReference R).tilted
        (fun u => -interactingCostMap R.β R.α R.retained R.region ξ u) := by
  rw [regionLaw, normalizedLaw_eq_tilted_log _ _ (regionWeight_pos R.n R.j R.β R.α R.retained R.region ξ)]
  change (groupReference R).tilted _ = _
  have h : (fun u => Real.log (regionWeight R.n R.j R.β R.α R.retained R.region ξ u)) =
      (fun u => -interactingCostMap R.β R.α R.retained R.region ξ u +
        -exteriorCost R.β R.α R.retained R.region ξ) := by
    funext u
    change Real.log (Real.exp (-(fixedCost R.n R.j R.β R.α R.retained
      (Function.updateFinset ξ R.region u)))) =
      -interactingCostMap R.β R.α R.retained R.region ξ u -
        exteriorCost R.β R.α R.retained R.region ξ
    rw [Real.log_exp, fixedCost_eq_interacting_add_exterior R.β R.α R.retained R.region,
      exteriorCost_update_eq]
    unfold interactingCostMap
    simp only [ContinuousMap.coe_mk]
    ring
  rw [h, tilted_add_const]

/-- The actual regular conditional mean, retaining the exterior in the
observable and conditioning the reference of the same regional law. -/
def regionalMean (R : Chart κ) (F : NoiseConfig R.n R.j → ℝ) (ξ : NoiseConfig R.n R.j) : ℝ :=
  ∫ u, F (Function.updateFinset ξ R.region u)
    ∂regionLaw R.n R.j R.β R.α (smallHaar R.r) R.retained R.region ξ

theorem abs_regionalMean_le (R : Chart κ) (F : NoiseConfig R.n R.j → ℝ) (ξ : NoiseConfig R.n R.j)
    {M : ℝ} (hM : ∀ u, |F u| ≤ M) : |regionalMean R F ξ| ≤ M := by
  let _ := smallHaar_probability R.radius_pos R.radius_le_pi
  let _ := regionLaw_probability R.n R.j R.β R.α (smallHaar R.r) R.retained R.region ξ
  have h := norm_integral_le_of_norm_le_const
    (f := fun u => F (Function.updateFinset ξ R.region u))
    (μ := regionLaw R.n R.j R.β R.α (smallHaar R.r) R.retained R.region ξ)
    (ae_of_all _ (fun u => by simpa only [Real.norm_eq_abs] using hM (Function.updateFinset ξ R.region u)))
  simpa [regionalMean, Real.norm_eq_abs, Measure.real] using h

theorem measurable_regionLaw_updateMean {n j : ℕ} (β α : ℝ) (V : Field n)
    (D : Finset (NoiseIndex n j)) (ν₀ : Measure SU2) [IsProbabilityMeasure ν₀]
    (F : NoiseConfig n j → ℝ) (hF : Measurable F) :
    Measurable (fun ξ => ∫ u, F (Function.updateFinset ξ D u) ∂regionLaw n j β α ν₀ V D ξ) := by
  let ν := Measure.pi (fun _ : D => ν₀)
  let fill (p : NoiseConfig n j × (D → SU2)) := Function.updateFinset p.1 D p.2
  let W := fixedWeight n j β α V
  have hfill : Continuous fill := by
    apply continuous_pi
    intro i
    dsimp only [fill, Function.updateFinset]
    split_ifs
    · exact (continuous_apply _).comp continuous_snd
    · exact (continuous_apply _).comp continuous_fst
  have hW : Continuous (fun p => W (fill p)) := W.continuous.comp hfill
  have hN : Measurable (fun p => W (fill p)*F (fill p)) := hW.measurable.mul (hF.comp hfill.measurable)
  have he (ξ : NoiseConfig n j) :
      (∫ u, F (fill (ξ,u)) ∂regionLaw n j β α ν₀ V D ξ) =
      (∫ u, W (fill (ξ,u))*F (fill (ξ,u)) ∂ν) / (∫ u, W (fill (ξ,u)) ∂ν) := by
    unfold regionLaw
    rw [normalizedLaw_eq_tilted_log _ _ (regionWeight_pos n j β α V D ξ), integral_tilted]
    simp only [Real.exp_log (regionWeight_pos n j β α V D ξ _),
      smul_eq_mul, div_mul_eq_mul_div, integral_div]
    rfl
  simp_rw [show (fun ξ => ∫ u, F (Function.updateFinset ξ D u) ∂regionLaw n j β α ν₀ V D ξ) =
    (fun ξ => (∫ u, W (fill (ξ,u))*F (fill (ξ,u)) ∂ν) / (∫ u, W (fill (ξ,u)) ∂ν)) from funext he]
  exact hN.stronglyMeasurable.integral_prod_right.measurable.div
    hW.stronglyMeasurable.integral_prod_right.measurable

theorem measurable_regionalMean (R : Chart κ) (F : NoiseConfig R.n R.j → ℝ) (hF : Measurable F) :
    Measurable (regionalMean R F) := by
  let _ := smallHaar_probability R.radius_pos R.radius_le_pi
  exact measurable_regionLaw_updateMean R.β R.α R.retained R.region (smallHaar R.r) F hF

/-- Changing a distant exterior root changes the normalized regular mean
by the spatial covariance with its thermal cost. Logarithmic exterior
representatives are needed only on the interacting collar. -/
theorem abs_regionalMean_sub_le (R : Chart Bool) (l : Link 4 R.n) (i : NoiseIndex R.n R.j)
    (hfar : 4 < dist l (origin R.n R.j i)) (ξ : Bool → NoiseConfig R.n R.j)
    (hξ : ∀ c v, v ∈ collar R.n R.j R.region → v ∉ R.region → ξ c v = exteriorGroup R c v)
    (hagree : ∀ v ∉ ({i} : Finset (NoiseIndex R.n R.j)), ξ false v = ξ true v)
    (hrep : ∀ v ∉ ({i} : Finset (NoiseIndex R.n R.j)), exteriorGroup R false v = exteriorGroup R true v)
    {P : ℝ} (hP : R.β * R.r^2/2 ≤ P)
    (htherm : ∀ c v, v ∉ R.region → R.β * potential (exteriorGroup R c v) ≤ P)
    (F : NoiseConfig R.n R.j → ℝ)
    (hF : ∀ x y, (∀ v, dist l (origin R.n R.j v) ≤ 4 → x v = y v) → F x = F y)
    (hcont : Continuous (fun q : R.system.Field => F (Function.updateFinset (ξ false) R.region (R.groupField q))))
    {M : ℝ} (hM : ∀ x, |F x| ≤ M) :
    let A := boundaryBudget R.α P R.bounds.retainedBudget
    let rate := R.updateRate
    |regionalMean R F (ξ true) - regionalMean R F (ξ false)| ≤
      (M*A*Real.exp (rate/2))*Real.exp (-(rate/32)*dist l (origin R.n R.j i)) := by
  intro A rate
  let ν := groupReference R
  let _ : IsProbabilityMeasure ν := groupReference_probability R
  let W b := interactingCostMap R.β R.α R.retained R.region (exteriorGroup R b)
  let S := W true - W false
  let mark (b : Bool) (u : R.region → SU2) := F (Function.updateFinset (ξ b) R.region u)
  obtain ⟨G,hG⟩ := (⟨fun q => mark false (R.groupField q), hcont⟩ : C(R.system.Field, ℝ)).exists_extension'
    (groupField_closedEmbedding R)
  have hGchart (q : R.system.Field) : G (R.groupField q) = mark false (R.groupField q) := congrFun hG q
  have he (b : Bool) (u : R.region → SU2) : mark b u = mark false u := by
    cases b
    · rfl
    · apply hF
      intro v hv
      have hne : v ∉ ({i} : Finset (NoiseIndex R.n R.j)) := by
        rw [mem_singleton]
        rintro rfl
        exact (not_lt_of_ge hv) hfar
      unfold Function.updateFinset
      split_ifs
      · rfl
      · exact (hagree v hne).symm
  have hmean (b : Bool) :
      regionalMean R F (ξ b) = expectation ν (affineWeight (W false) S (if b then 1 else 0)) G := by
    let t : ℝ := if b then 1 else 0
    have ht : t ∈ Set.Icc (0:ℝ) 1 := by cases b <;> simp [t]
    let Q := lineChart R ht
    let H := affineWeight (W false) S t
    have hlaw : regionLaw R.n R.j R.β R.α (smallHaar R.r) R.retained R.region (ξ b) =
        normalizedLaw ν H := by
      rw [regionLaw_collar R.n R.j R.β R.α (smallHaar R.r) R.retained R.region
        (ξ b) (exteriorGroup R b) (hξ b), regionLaw_eq_interactingTilt R,
        normalizedLaw_eq_tilted_log _ _ (fun u => Real.exp_pos _)]
      apply congrArg ν.tilted
      funext u
      change -W b u = Real.log (Real.exp (-(W false u + t*(W true u-W false u))))
      rw [Real.log_exp]
      cases b <;> simp [t]
    have hmap : MeasurePreserving R.groupField Q.system.law (normalizedLaw ν H) := by
      change MeasurePreserving R.groupField Q.system.law
        (normalizedLaw (groupReference R) (affineWeight (W false) (W true - W false) t))
      rw [normalizedLaw_affine_eq R ht]
      exact measurePreserving_groupCost Q
    have hemb := (groupField_closedEmbedding R).measurableEmbedding
    unfold regionalMean
    rw [hlaw, ← integral_normalizedLaw ν H (fun u => Real.exp_pos _) G]
    calc
      _ = ∫ q, mark b (R.groupField q) ∂Q.system.law := (hmap.integral_comp hemb (mark b)).symm
      _ = ∫ q, G (R.groupField q) ∂Q.system.law :=
        integral_congr_ae (ae_of_all _ (fun q => (he b _).trans (hGchart q).symm))
      _ = _ := hmap.integral_comp hemb G
  rw [hmean true, hmean false]
  change |expectation ν (affineWeight (W false) S 1) G -
    expectation ν (affineWeight (W false) S 0) G| ≤ _
  apply abs_affineExpectation_sub_le ν
  intro t ht
  let Q := lineChart R (t := t) ⟨ht.1.le, ht.2.le⟩
  have hGlocal : WilsonLocalResponse.DependsOn (Q.system.ball 4 l) (G.comp Q.groupField) := by
    intro x y h
    change G (R.groupField x) = G (R.groupField y)
    rw [hGchart, hGchart]
    apply hF
    intro v hv
    unfold Function.updateFinset
    split_ifs with hd
    · exact congrArg (fun z : Metric.closedBall (0:Vector) R.r => expChart z.val)
        (h ⟨v,hd⟩ ((FiniteRangeGibbs.mem_ball _ _ _ _).mpr hv))
    · rfl
  have hp : 0 ≤ P := (show 0 ≤ R.β * R.r^2/2 by
    have hβ := R.bounds.coupling_pos
    positivity).trans hP
  have hA : 0 ≤ A := boundaryBudget_nonneg R.width_pos.le hp R.bounds.retainedBudget_nonneg
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM 1)
  have hS := boundaryMark_spec Q i false true hrep hP htherm
  have hSlocal : WilsonLocalResponse.DependsOn (Q.system.ball 4 (origin R.n R.j i))
      (S.comp Q.groupField) := by
    intro x y h
    exact hS.1 (Q.groupField x) (Q.groupField y)
      (fun v hv => congrArg (fun z : Metric.closedBall (0:Vector) R.r => expChart z.val) (h v hv))
  have hb := covariance_groupCost_le_of_comp Q l (origin R.n R.j i) G S hGlocal hSlocal hM₀ hA
    (fun q => by change |G (R.groupField q)| ≤ M; rw [hGchart]; exact hM _) hS.2
  have ht' : (groupReference Q).tilted (fun u => -groupCost Q u) =
      normalizedLaw ν (affineWeight (W false) S t) :=
    (normalizedLaw_affine_eq R ⟨ht.1.le, ht.2.le⟩).symm
  change |covariance G S ((groupReference Q).tilted (fun u => -groupCost Q u))| ≤ _ at hb
  rw [ht', covariance_normalizedLaw ν _ (fun u => Real.exp_pos _) G S] at hb
  exact hb

private theorem abs_regionalMean_insert_le (R : Chart κ) (l : Link 4 R.n) (i : NoiseIndex R.n R.j)
    (hfar : 4 < dist l (origin R.n R.j i)) (a b : κ) (ξ : κ → NoiseConfig R.n R.j)
    (hξ : ∀ c v, v ∈ collar R.n R.j R.region → v ∉ R.region → ξ c v = exteriorGroup R c v)
    {P : ℝ} (hP : R.β * R.r^2/2 ≤ P)
    (htherm : ∀ c v, v ∉ R.region → R.β * potential (exteriorGroup R c v) ≤ P)
    (F : NoiseConfig R.n R.j → ℝ)
    (hF : ∀ x y, (∀ v, dist l (origin R.n R.j v) ≤ 4 → x v = y v) → F x = F y)
    (hcont : ∀ x, Continuous (fun q : R.system.Field => F (Function.updateFinset x R.region (R.groupField q))))
    {M : ℝ} (hM : ∀ x, |F x| ≤ M) (S : Finset (NoiseIndex R.n R.j)) :
    let J (T : Finset (NoiseIndex R.n R.j)) := regionalMean R F (patchedExterior T (ξ a) (ξ b))
    let A := boundaryBudget R.α P R.bounds.retainedBudget
    let rate := R.updateRate
    |J (insert i S) - J S| ≤ (M*A*Real.exp (rate/2))*Real.exp (-(rate/32)*dist l (origin R.n R.j i)) := by
  intro J A rate
  let mask (c : Bool) := if c then insert i S else S
  let Q := maskedChart R a b mask
  let X := fun c => patchedExterior (mask c) (ξ a) (ξ b)
  have he (c : Bool) : exteriorGroup Q c =
      patchedExterior (mask c) (exteriorGroup R a) (exteriorGroup R b) :=
    exteriorGroup_maskedChart R a b mask c
  have hc (c : Bool) (v : NoiseIndex R.n R.j) (hv : v ∈ collar R.n R.j R.region) (hd : v ∉ R.region) :
      X c v = exteriorGroup Q c v := by
    simp only [X, he, patchedExterior_apply]
    split_ifs <;> exact hξ _ _ hv hd
  have hpatch (x y : NoiseConfig R.n R.j) (v : NoiseIndex R.n R.j) (hv : v ∉ ({i} : Finset (NoiseIndex R.n R.j))) :
      patchedExterior (mask false) x y v = patchedExterior (mask true) x y v := by
    simp only [mem_singleton] at hv
    simp only [mask, Bool.false_eq_true, ↓reduceIte, patchedExterior_apply, mem_insert, hv, false_or]
  have hchange (v : NoiseIndex R.n R.j) (hv : v ∉ ({i} : Finset (NoiseIndex R.n R.j))) :
      X false v = X true v := hpatch _ _ _ hv
  have hrep (v : NoiseIndex R.n R.j) (hv : v ∉ ({i} : Finset (NoiseIndex R.n R.j))) :
      exteriorGroup Q false v = exteriorGroup Q true v := by
    rw [he, he]
    exact hpatch _ _ _ hv
  have hthermal (c : Bool) (v : NoiseIndex R.n R.j) (hv : v ∉ R.region) :
      R.β * potential (exteriorGroup Q c v) ≤ P := by
    rw [he, patchedExterior_apply]
    split_ifs <;> exact htherm _ _ hv
  exact abs_regionalMean_sub_le Q l i hfar X hc hchange hrep hP hthermal F hF (hcont (X false)) hM

variable {n j : ℕ}

/-- Exterior roots of a prescribed subset that are within the given radius. -/
def exteriorBall (E : Finset (NoiseIndex n j)) (l : Link 4 n) (s : ℕ) : Finset (NoiseIndex n j) :=
  (rootBall E l s).map (Function.Embedding.subtype (· ∈ E))

@[simp]
theorem mem_exteriorBall {E : Finset (NoiseIndex n j)} {l : Link 4 n} {s : ℕ} {i : NoiseIndex n j} :
    i ∈ exteriorBall E l s ↔ i ∈ E ∧ dist l (origin n j i) ≤ (s : ℝ) := by
  constructor
  · intro h
    obtain ⟨v,hv,rfl⟩ := mem_map.mp h
    exact ⟨v.property, (mem_rootBall E _ _ _).mp hv⟩
  · rintro ⟨hi,hd⟩
    exact mem_map.mpr ⟨⟨i,hi⟩, (mem_rootBall E _ _ _).mpr hd, rfl⟩

theorem exteriorBall_mono (E : Finset (NoiseIndex n j)) (l : Link 4 n) :
    Monotone (exteriorBall E l) := by
  intro s t hst i hi
  obtain ⟨hE,hd⟩ := mem_exteriorBall.mp hi
  exact mem_exteriorBall.mpr ⟨hE,hd.trans (by exact_mod_cast hst)⟩

variable (E : Finset (NoiseIndex n j)) (l : Link 4 n)
variable (L : NoiseConfig n j → ℝ) (ξ : NoiseConfig n j)

/-- Overlay the exterior values within the radius, holding all original
pins outside the prescribed subset fixed. -/
def maskedMean (x : NoiseConfig n j) (s : ℕ) : ℝ := L (patchedExterior (exteriorBall E l s) ξ x)

/-- The first term is the difference of the means at radius four. Each
successive term is the difference of their increments at the next radius. -/
def pairedMeanShell (x y : NoiseConfig n j) : ℕ → ℝ
  | 0 => maskedMean E l L ξ x 4 - maskedMean E l L ξ y 4
  | s+1 => (maskedMean E l L ξ x (4+s+1) - maskedMean E l L ξ x (4+s)) -
    (maskedMean E l L ξ y (4+s+1) - maskedMean E l L ξ y (4+s))

theorem pairedMeanShell_swap (x y : NoiseConfig n j) (s : ℕ) :
    pairedMeanShell E l L ξ y x s = -pairedMeanShell E l L ξ x y s := by
  cases s <;> simp only [pairedMeanShell] <;> ring

theorem measurable_pairedMeanShell (hL : Measurable L) (s : ℕ) :
    Measurable (fun p : NoiseConfig n j × NoiseConfig n j => pairedMeanShell E l L ξ p.1 p.2 s) := by
  have hm (t : ℕ) : Measurable (fun x => maskedMean E l L ξ x t) :=
    hL.comp (WilsonReplicaPartition.continuous_patchedExterior _ _).measurable
  cases s with
  | zero => exact ((hm 4).comp measurable_fst).sub ((hm 4).comp measurable_snd)
  | succ s =>
    have h := (hm (4+s+1)).sub (hm (4+s))
    exact (h.comp measurable_fst).sub (h.comp measurable_snd)

theorem pairedMeanShell_congr (x y x' y' : NoiseConfig n j) (s : ℕ)
    (hx : ∀ i ∈ exteriorBall E l (4+s), x i = x' i)
    (hy : ∀ i ∈ exteriorBall E l (4+s), y i = y' i) :
    pairedMeanShell E l L ξ x y s = pairedMeanShell E l L ξ x' y' s := by
  have hm (u v : NoiseConfig n j) (h : ∀ i ∈ exteriorBall E l (4+s), u i = v i)
      (t : ℕ) (ht : t ≤ 4+s) : maskedMean E l L ξ u t = maskedMean E l L ξ v t := by
    apply congrArg L
    funext i
    simp only [patchedExterior_apply]
    split_ifs with hi
    · exact h i (exteriorBall_mono E l ht hi)
    · rfl
  cases s with
  | zero => rw [pairedMeanShell, pairedMeanShell, hm x x' hx 4 le_rfl, hm y y' hy 4 le_rfl]
  | succ s =>
    rw [pairedMeanShell, pairedMeanShell, hm x x' hx (4+s+1) (by omega), hm y y' hy (4+s+1) (by omega),
      hm x x' hx (4+s) (by omega), hm y y' hy (4+s) (by omega)]

private theorem sum_pairedMeanShell (x y : NoiseConfig n j) (s : ℕ) :
    (∑ t ∈ range (s+1), pairedMeanShell E l L ξ x y t) =
      maskedMean E l L ξ x (4+s) - maskedMean E l L ξ y (4+s) := by
  induction s with
  | zero => simp [pairedMeanShell]
  | succ s ih =>
    rw [sum_range_succ, ih]
    simp only [pairedMeanShell, Nat.add_succ]
    ring

/-- Reconstruct the exact paired conditional mean difference from a finite
sum of local, odd shell terms. -/
theorem pairedMean_eq_sum_shell (x y : NoiseConfig n j) (s : ℕ)
    (hcover : ∀ i ∈ E, dist l (origin n j i) ≤ ((4+s : ℕ):ℝ)) :
    (∑ t ∈ range (s+1), pairedMeanShell E l L ξ x y t) =
      L (patchedExterior E ξ x) - L (patchedExterior E ξ y) := by
  have he : exteriorBall E l (4+s) = E := by
    ext i
    exact mem_exteriorBall.trans ⟨And.left, fun h => ⟨h,hcover i h⟩⟩
  rw [sum_pairedMeanShell]
  simp only [maskedMean, he]

private theorem abs_maskedMean_succ_sub_le (R : Chart κ) (a b : κ) (E : Finset (NoiseIndex R.n R.j))
    (l : Link 4 R.n) (s : ℕ) (hs : 4 ≤ s) (ξ : κ → NoiseConfig R.n R.j)
    (hξ : ∀ c v, v ∈ collar R.n R.j R.region → v ∉ R.region → ξ c v = exteriorGroup R c v)
    {P : ℝ} (hP : R.β * R.r^2/2 ≤ P)
    (htherm : ∀ c v, v ∉ R.region → R.β * potential (exteriorGroup R c v) ≤ P)
    (F : NoiseConfig R.n R.j → ℝ)
    (hF : ∀ x y, (∀ v, dist l (origin R.n R.j v) ≤ 4 → x v = y v) → F x = F y)
    (hcont : ∀ x, Continuous (fun q : R.system.Field => F (Function.updateFinset x R.region (R.groupField q))))
    {M : ℝ} (hM : ∀ x, |F x| ≤ M) :
    let L := regionalMean R F
    let A := boundaryBudget R.α P R.bounds.retainedBudget
    let rate := R.updateRate
    let η := rate/32
    |maskedMean E l L (ξ a) (ξ b) (s+1) - maskedMean E l L (ξ a) (ξ b) s| ≤
      M*A*Real.exp (rate/2+η)*volumeFactor (η/8) R.j*Real.exp (-(7*η/8)*((s+1:ℕ):ℝ)) := by
  intro L A rate η
  let S := exteriorBall E l s
  let U := exteriorBall E l (s+1)
  let Δ := U \ S
  let J (T : Finset (NoiseIndex R.n R.j)) := L (patchedExterior T (ξ a) (ξ b))
  let K := M*A*Real.exp (rate/2)*Real.exp (-η*s)
  have hη : 0 < η := div_pos (R.updateRate_pos) (by norm_num)
  have hp : 0 ≤ P := (show 0 ≤ R.β * R.r^2/2 by
    have hβ := R.bounds.coupling_pos
    positivity).trans hP
  have hA : 0 ≤ A := boundaryBudget_nonneg R.width_pos.le hp R.bounds.retainedBudget_nonneg
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM 1)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hstep (T : Finset (NoiseIndex R.n R.j)) (i : NoiseIndex R.n R.j) (hi : i ∈ Δ) :
      |J (insert i T) - J T| ≤ K := by
    obtain ⟨hU,hS⟩ := mem_sdiff.mp hi
    have hd : (s:ℝ) < dist l (origin R.n R.j i) := lt_of_not_ge (fun h =>
      hS (mem_exteriorBall.mpr ⟨(mem_exteriorBall.mp hU).1,h⟩))
    have hfar : 4 < dist l (origin R.n R.j i) := lt_of_le_of_lt (by exact_mod_cast hs) hd
    have h := abs_regionalMean_insert_le R l i hfar a b ξ hξ hP htherm F hF hcont hM T
    exact h.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hd.le (neg_nonpos.mpr hη.le))) (by positivity))
  have he : S ∪ Δ = U := by rw [union_comm, sdiff_union_of_subset (exteriorBall_mono E l (Nat.le_succ s))]
  have h := abs_insertions_le J S Δ K hstep
  rw [he] at h
  have hc : (Δ.card : ℝ) ≤ volumeFactor (η/8) R.j * Real.exp ((η/8)*((s+1:ℕ):ℝ)) := by
    apply (by exact_mod_cast card_le_card sdiff_subset : (Δ.card : ℝ) ≤ (U.card : ℝ)).trans
    simp only [U, exteriorBall, card_map]
    have hε : 0 < η/8 := div_pos hη (by norm_num)
    exact card_rootBall_le E hε l ((s+1:ℕ):ℝ)
  exact h.trans ((mul_le_mul_of_nonneg_right hc hK).trans_eq (shell_envelope s))

/-- Uniform thermal envelope for the actual paired conditional-mean shells
at every finite radius. The first shell pays the two bounded marks. -/
theorem abs_regional_pairedMeanShell_le (R : Chart κ) (a b c : κ) (E : Finset (NoiseIndex R.n R.j))
    (l : Link 4 R.n) (s : ℕ) (ξ : κ → NoiseConfig R.n R.j)
    (hξ : ∀ u v, v ∈ collar R.n R.j R.region → v ∉ R.region → ξ u v = exteriorGroup R u v)
    {P : ℝ} (hP : R.β * R.r^2/2 ≤ P)
    (htherm : ∀ u v, v ∉ R.region → R.β * potential (exteriorGroup R u v) ≤ P)
    (F : NoiseConfig R.n R.j → ℝ)
    (hF : ∀ x y, (∀ v, dist l (origin R.n R.j v) ≤ 4 → x v = y v) → F x = F y)
    (hcont : ∀ x, Continuous (fun q : R.system.Field => F (Function.updateFinset x R.region (R.groupField q))))
    {M : ℝ} (hM : ∀ x, |F x| ≤ M) :
    let L := regionalMean R F
    let A := boundaryBudget R.α P R.bounds.retainedBudget
    let rate := R.updateRate
    let η := rate/32
    |pairedMeanShell E l L (ξ a) (ξ b) (ξ c) s| ≤
      if s = 0 then 2*M else 2*M*A*Real.exp (rate/2+η)*volumeFactor (η/8) R.j*
        Real.exp (-(7*η/8)*((4+s:ℕ):ℝ)) := by
  intro L A rate η
  cases s with
  | zero =>
    simp only [pairedMeanShell, maskedMean]
    change _ ≤ 2*M
    apply (abs_sub _ _).trans
    linarith only [abs_regionalMean_le R F (patchedExterior (exteriorBall E l 4) (ξ a) (ξ b)) hM,
      abs_regionalMean_le R F (patchedExterior (exteriorBall E l 4) (ξ a) (ξ c)) hM]
  | succ s =>
    simp only [pairedMeanShell, Nat.succ_ne_zero, ite_false, Nat.add_succ]
    apply (abs_sub _ _).trans
    have hb := abs_maskedMean_succ_sub_le R a b E l (4+s) (by omega) ξ hξ hP htherm F hF hcont hM
    have hc := abs_maskedMean_succ_sub_le R a c E l (4+s) (by omega) ξ hξ hP htherm F hF hcont hM
    linarith only [hb,hc]

end Mettapedia.QuantumTheory.YangMills.WilsonReplicaChart
