/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonReplicaPartition
import Mettapedia.QuantumTheory.YangMills.WilsonReplicaPaths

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
open SU2WilsonCoordinates (Vector expChart logDomain logHaar smallHaar smallHaar_probability
  measurableSet_chartBall measurePreserving_smallHaar pi_cond_logHaar_ball_eq haarJacobian productJacobian productJacobian_pos
  potential_expChart)
open SU2WilsonBlockIntegration (potential potential_bounds)
open SU2WilsonAveragedRootedHistory (NoiseIndex NoiseConfig)
open SU2WilsonAveragedRegional (collar touching)
open SU2WilsonAveragedResolvent (origin)
open WilsonCurrentSourceGeometry (factorSupport_distance)
open StrongCouplingCrossing (Link Plaquette)
open SU2WilsonAssembly.ScaleTwo (plaquetteAction plaquetteAction_apply totalAction_apply)
open WilsonHistoryLocalConfinement (upperCostFactor upperCostFactor_pos)
open SU2WilsonAveragedFixedRoot (fixedCost fixedWeight)
open SU2WilsonAveragedFiniteEnergy (fixedWeight_pos)
open SU2WilsonAveragedSmallFieldHessian (fixedLogHamiltonian fixedSmallFieldRadius_le
  exp_neg_fixedLogHamiltonian fixedSmallFieldBeta_pos)
open SU2WilsonAveragedSmallFieldVariance (exp_freeze)
open Mettapedia.ProbabilityTheory.LogConcave (freezeCoordinates freezeCoordinates_apply closedBallPiInclusion)
open Mettapedia.ProbabilityTheory.ConditionalMoments (measurePreserving_tilted_measurable tilted_add_const)
open WilsonCollarSpatial (Chart affineWeight)
open WilsonCollarNormalization (chartBall_eq_potential_lt)
open WilsonCollarPartition (interactingCostMap exteriorCost fixedCost_eq_interacting_add_exterior
  exteriorCost_update_eq abs_interactingCost_sub_le interactingCostMap_sub_depends
  interactingCost_rectangle regionalLogPartition)
open WilsonReplicaPartition (abs_regionalLogPartition_mixed_le_of_covariance
  disjoint_touching_singletons_of_far patchedExterior patchedExterior_apply earlierBall earlierBall_mono
  exteriorIncrement shellIncrement abs_regional_shellIncrement_le shellActivation shellActivation_spec)
open WilsonReplicaPaths (volumeFactor volumeFactor_nonneg rootBall mem_rootBall card_rootBall_le)
open WilsonBlockElimination (normalizedLaw normalizedLaw_eq_tilted_log covariance_normalizedLaw)
open _root_.ProbabilityTheory (variance covariance covariance_map variance_le_sq_of_bounded)
open SU2WilsonSmallField.Spatial (FiniteRangeGibbs)
open SU2WilsonSmallField (log_productJacobian_freeze)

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
    ((R.exterior_le k i hi).trans (fixedSmallFieldRadius_le _ _)).trans_lt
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

/-- The regular spatial estimate under the actual group tilt.
The mark bounds are required only on the closed logarithmic chart. -/
theorem covariance_groupCost_le (R : Chart κ) (l k : Link 4 R.n) (F G : C(R.region → SU2, ℝ))
    (hF : WilsonLocalResponse.DependsOn (R.system.ball 4 l) F)
    (hG : WilsonLocalResponse.DependsOn (R.system.ball 4 k) G)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hFA : ∀ q : R.system.Field, |F (R.groupField q)| ≤ A)
    (hGB : ∀ q : R.system.Field, |G (R.groupField q)| ≤ B) :
    let rate := Chart.updateRate R.α R.j
    |covariance F G ((groupReference R).tilted (fun u => -groupCost R u))| ≤
      (A*B*Real.exp (rate/2))*Real.exp (-(rate/32)*dist l k) := by
  intro rate
  let _ := R.system.probability
  let f := F.comp R.groupField
  let g := G.comp R.groupField
  have hf : WilsonLocalResponse.DependsOn (R.system.ball 4 l) f := by
    intro x y h
    exact hF (R.groupField x) (R.groupField y)
      (fun i hi => congrArg (fun v : Metric.closedBall (0 : Vector) R.r => expChart v.val) (h i hi))
  have hg : WilsonLocalResponse.DependsOn (R.system.ball 4 k) g := by
    intro x y h
    exact hG (R.groupField x) (R.groupField y)
      (fun i hi => congrArg (fun v : Metric.closedBall (0 : Vector) R.r => expChart v.val) (h i hi))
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
  have h := R.covariance_decay l k f g hf hg (sq_nonneg A) (sq_nonneg B) (hv f hFA) (hv g hGB)
  rwa [← mul_pow, Real.sqrt_sq (mul_nonneg hA hB)] at h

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

private theorem scaled_plaquette_le_zero (R : Chart κ) (p : Plaquette 4 R.n) :
    R.β * plaquetteAction p R.retained ≤ 0 := by
  have hβ := (fixedSmallFieldBeta_pos R.width_pos R.j).trans_le R.coupling
  have hp := single_le_sum (f := fun p => plaquetteAction p R.retained)
    (fun p _ => by rw [plaquetteAction_apply]; exact (potential_bounds _).1) (mem_univ p)
  have hsum : (∑ p, plaquetteAction p R.retained) = 0 := by
    simpa only [totalAction_apply, plaquetteAction_apply] using R.flat
  rw [hsum] at hp
  exact mul_nonpos_of_nonneg_of_nonpos hβ.le hp

private theorem boundaryMark_spec (R : Chart κ) (i : NoiseIndex R.n R.j) (a b : κ)
    (hagree : ∀ q ∉ ({i} : Finset (NoiseIndex R.n R.j)), exteriorGroup R a q = exteriorGroup R b q)
    {P : ℝ} (hP : R.β * R.r^2/2 ≤ P)
    (hξ : ∀ c q, q ∉ R.region → R.β * potential (exteriorGroup R c q) ≤ P) :
    let S := interactingCostMap R.β R.α R.retained R.region (exteriorGroup R b) -
      interactingCostMap R.β R.α R.retained R.region (exteriorGroup R a)
    WilsonLocalResponse.DependsOn (R.system.ball 4 (origin R.n R.j i)) S ∧
      ∀ q : R.system.Field, |S (R.groupField q)| ≤ 2212 * upperCostFactor R.α * P := by
  intro S
  constructor
  · intro x y h
    apply interactingCostMap_sub_depends R.β R.α R.retained R.region {i} _ _ hagree
    intro k hk
    exact h k ((FiniteRangeGibbs.mem_ball _ _ _ _).mpr (collar_singleton_distance i k hk))
  · intro q
    have hβ := (fixedSmallFieldBeta_pos R.width_pos R.j).trans_le R.coupling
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
    have h := abs_interactingCost_sub_le hβ R.width_pos.le hp le_rfl R.retained (scaled_plaquette_le_zero R) R.region {i}
      _ _ he (fun v _ => hfield b v) (fun v _ => hfield a v)
    simpa only [S, ContinuousMap.sub_apply, interactingCostMap, ContinuousMap.coe_mk,
      card_singleton, Nat.cast_one, mul_one, mul_zero, add_zero, mul_assoc] using h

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
    let A := 2212 * upperCostFactor R.α * P
    let rate := Chart.updateRate R.α R.j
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
    have hβ := (fixedSmallFieldBeta_pos R.width_pos R.j).trans_le R.coupling
    have hp : 0 ≤ P := (show 0 ≤ R.β * R.r^2/2 by positivity).trans hP
    dsimp only [A]
    positivity [upperCostFactor_pos R.width_pos.le]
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

private def patchedChart (R : Chart κ) (a b : κ) (S : Finset (NoiseIndex R.n R.j)) (i k : NoiseIndex R.n R.j) :
    Chart (Bool × Bool) where
  n := R.n
  j := R.j
  α := R.α
  width_pos := R.width_pos
  β := R.β
  coupling := R.coupling
  retained := R.retained
  flat := R.flat
  region := R.region
  r := R.r
  radius_pos := R.radius_pos
  radius_le := R.radius_le
  exterior := fun c v => if v ∈ cornerPatch S i k c then R.exterior b v else R.exterior a v
  exterior_le := by
    intro c v hv
    split_ifs
    · exact R.exterior_le b v hv
    · exact R.exterior_le a v hv
  coefficient := fun _ => 1/4
  coefficient_nonneg := by intro _; norm_num
  coefficient_sum := by simp only [Fintype.sum_prod_type, Fintype.sum_bool]; norm_num

private theorem exteriorGroup_patchedChart (R : Chart κ) (a b : κ)
    (S : Finset (NoiseIndex R.n R.j))
    (i k : NoiseIndex R.n R.j) (c : Bool × Bool) :
    exteriorGroup (patchedChart R a b S i k) c =
      patchedExterior (cornerPatch S i k c) (exteriorGroup R a) (exteriorGroup R b) := by
  funext v
  rw [patchedExterior_apply]
  change expChart (if v ∈ cornerPatch S i k c then R.exterior b v else R.exterior a v) = _
  split_ifs <;> rfl

/-- Within the ordered exterior expansion, adding one distant earlier
root changes the singleton increment by the thermal mixed response. -/
theorem abs_exteriorIncrement_change_le (R : Chart κ) (a b : κ)
    (i k : NoiseIndex R.n R.j) (hfar : 4 < dist (origin R.n R.j i) (origin R.n R.j k))
    {P : ℝ} (hP : R.β * R.r^2/2 ≤ P)
    (hξ : ∀ c v, v ∉ R.region → R.β * potential (exteriorGroup R c v) ≤ P)
    (S : Finset (NoiseIndex R.n R.j)) :
    let L := regionalLogPartition R.β R.α R.retained R.region (groupReference R)
    let A := 2212 * upperCostFactor R.α * P
    let rate := Chart.updateRate R.α R.j
    |exteriorIncrement L (exteriorGroup R a) (exteriorGroup R b) i (insert k S) -
      exteriorIncrement L (exteriorGroup R a) (exteriorGroup R b) i S| ≤
        (A^2 * Real.exp (rate/2))*Real.exp (-(rate/32)*dist (origin R.n R.j i) (origin R.n R.j k)) := by
  intro L A rate
  let Q := patchedChart R a b S i k
  let X (W : Finset (NoiseIndex R.n R.j)) :=
    patchedExterior W (exteriorGroup R a) (exteriorGroup R b)
  have he (c : Bool × Bool) :
      exteriorGroup Q c = X (cornerPatch S i k c) := exteriorGroup_patchedChart R a b S i k c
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

/-- Sum the mixed response over the actual newly inserted roots.
The resulting far-shell bound has one spatial decay factor after
the uniform volume count. -/
theorem abs_shellIncrement_far_le (R : Chart κ) (b₀ b₁ : κ) {m : ℕ} (e : Fin m ↪ NoiseIndex R.n R.j)
    (a : Fin m) (s : ℕ) (hs : 4 ≤ s)
    {P : ℝ} (hP : R.β * R.r^2/2 ≤ P)
    (hξ : ∀ c v, v ∉ R.region → R.β * potential (exteriorGroup R c v) ≤ P) :
    let L := regionalLogPartition R.β R.α R.retained R.region (groupReference R)
    let A := 2212 * upperCostFactor R.α * P
    let rate := Chart.updateRate R.α R.j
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
  have hη : 0 < η := div_pos (Chart.updateRate_pos R.width_pos R.j) (by norm_num)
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
  have htel (W : Finset (NoiseIndex R.n R.j)) (hW : W ⊆ Δ) :
      |J (S ∪ W) - J S| ≤ (W.card : ℝ) * K := by
    induction W using Finset.induction_on with
    | empty => simp
    | @insert k T hk ih =>
      have h₁ := hstep (S ∪ T) k (hW (mem_insert_self _ _))
      have h₂ := ih ((subset_insert _ _).trans hW)
      rw [union_insert, card_insert_of_notMem hk, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      calc
        _ = |(J (insert k (S ∪ T)) - J (S ∪ T))+(J (S ∪ T) - J S)| := by congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (by linarith only [h₁,h₂])
  have he : S ∪ Δ = U := by rw [union_comm, sdiff_union_of_subset (earlierBall_mono e a (Nat.le_succ s))]
  have hshell := htel Δ (Subset.refl _)
  rw [he] at hshell
  have hc : (Δ.card : ℝ) ≤ volumeFactor (η/8) R.j * Real.exp ((η/8)*((s+1:ℕ):ℝ)) :=
    (by exact_mod_cast card_le_card sdiff_subset : (Δ.card : ℝ) ≤ (U.card : ℝ)).trans
      (card_earlierBall R e a (s+1) (div_pos hη (by norm_num)))
  apply hshell.trans
  apply (mul_le_mul_of_nonneg_right hc hK).trans
  apply le_of_eq
  dsimp only [K]
  have hex : Real.exp ((η/8)*((s+1:ℕ):ℝ)) * Real.exp (rate/2) * Real.exp (-η*s) =
      Real.exp (rate/2+η) * Real.exp (-(7*η/8)*((s+1:ℕ):ℝ)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    push_cast
    ring
  calc
    _ = A^2 * volumeFactor (η/8) R.j *
        (Real.exp ((η/8)*((s+1:ℕ):ℝ)) * Real.exp (rate/2) * Real.exp (-η*s)) := by ring
    _ = _ := by rw [hex]; ring

/-- The exact regular factor has this shell envelope at every radius.
The first term pays the contact shells. The second term uses the spatial
covariance and the torus shell count. For a thermal cap, the amplitude
has no explicit power of the inverse coupling. -/
def thermalShellBound (α : ℝ) (j : ℕ) (P : ℝ) (s : ℕ) : ℝ :=
  let rate := Chart.updateRate α j
  let η := rate/32
  let A := 2212 * upperCostFactor α * P
  (2*A*Real.exp (4*η) + A^2*Real.exp (rate/2+η)*volumeFactor (η/8) j) *
    Real.exp (-(7*η/8)*s)

theorem abs_shellIncrement_le (R : Chart κ) (b₀ b₁ : κ) {m : ℕ}
    (e : Fin m ↪ NoiseIndex R.n R.j) (a : Fin m) (s : ℕ)
    {P : ℝ} (hP : R.β * R.r^2/2 ≤ P)
    (hξ : ∀ c v, v ∉ R.region → R.β * potential (exteriorGroup R c v) ≤ P) :
    |shellIncrement (regionalLogPartition R.β R.α R.retained R.region (groupReference R))
      e (exteriorGroup R b₀) (exteriorGroup R b₁) a s| ≤ thermalShellBound R.α R.j P s := by
  let rate := Chart.updateRate R.α R.j
  let η := rate/32
  let A := 2212 * upperCostFactor R.α * P
  let B := A^2*Real.exp (rate/2+η)*volumeFactor (η/8) R.j
  have hβ := (fixedSmallFieldBeta_pos R.width_pos R.j).trans_le R.coupling
  have hη : 0 < η := div_pos (Chart.updateRate_pos R.width_pos R.j) (by norm_num)
  have hp : 0 ≤ P := (show 0 ≤ R.β * R.r^2/2 by positivity).trans hP
  have hA : 0 ≤ A := mul_nonneg
    (mul_nonneg (by norm_num) (upperCostFactor_pos R.width_pos.le).le) hp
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
    have h := abs_regional_shellIncrement_le hβ R.width_pos.le hp (uV := 0) le_rfl
      R.retained (scaled_plaquette_le_zero R) R.region ν e (exteriorGroup R b₀) (exteriorGroup R b₁) a
      (fun i _ hi => hξ b₀ i hi) (fun i _ hi => hξ b₁ i hi) hν s
    have hn : (if s = 0 then (2212 : ℝ) else 4424) * (upperCostFactor R.α * P + 128 * 0) ≤ 2*A := by
      dsimp only [A]
      split_ifs <;> nlinarith only [(upperCostFactor_pos R.width_pos.le).le, hp,
        mul_nonneg (upperCostFactor_pos R.width_pos.le).le hp]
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
    let B := thermalShellBound R.α R.j P s
    let q := shellActivation L e (X b₀) a s B (X b₁, X b₂)
    let J := shellIncrement L e (X b₀) (X b₁) a s + shellIncrement L e (X b₀) (X b₂) a s
    q ∈ Set.Icc 0 1 ∧ q ≤ 4*B ∧ Real.exp J * q + Real.exp (-(2*B)) = Real.exp J := by
  intro L X B q J
  exact shellActivation_spec L e (X b₀) a s B (X b₁, X b₂)
    (abs_shellIncrement_le R b₀ b₁ e a s hP hξ) (abs_shellIncrement_le R b₀ b₂ e a s hP hξ)

end Mettapedia.QuantumTheory.YangMills.WilsonReplicaChart
