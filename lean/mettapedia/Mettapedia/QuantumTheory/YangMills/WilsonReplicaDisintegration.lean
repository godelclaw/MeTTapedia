/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonReplicaChart
import Mettapedia.ProbabilityTheory.ReplicaSwitching

/-!
# Exact regular-interior integration on a Wilson replica pattern

A free root fails the chart if either replica fails it. For a prescribed
pattern, all roots outside it have the original chart restriction.
Integrating a chosen good interior leaves its two literal Haar masses,
the exterior-only factors, and the normalized regional laws.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

open Finset MeasureTheory
open scoped Classical Topology

namespace Mettapedia.QuantumTheory.YangMills.WilsonReplicaDisintegration

open SU2WilsonBlockPilot (SU2)
open SU2WilsonAveragedBlock (Field)
open SU2WilsonCoordinates (smallHaar smallHaar_probability chartBall measurableSet_chartBall)
open SU2WilsonAveragedRootedHistory (NoiseIndex NoiseConfig)
open SU2WilsonAveragedFixedRoot (fixedCost fixedWeight)
open SU2WilsonAveragedFiniteEnergy (fixedWeight_pos)
open SU2WilsonAveragedRegional (regionWeight regionWeight_pos regionLaw regionLaw_probability
  FactorIndex touching collar subset_collar factorSupport factorValue factorValue_depends)
open WilsonCollarNormalization (chartEvent measurableSet_chartEvent cond_volume_chartEvent)
open WilsonCollarPartition (exteriorCost interactingWeight interactingWeight_pos regionalLogPartition)
open WilsonHistoryCollarConcentration (pinnedLaw)
open SU2WilsonAveragedResolvent (origin)
open WilsonCurrentSourceGeometry (factorSupport_distance)
open WilsonReplicaPaths (shortGraph)
open WilsonBlockElimination (normalizedLaw integral_normalizedLaw_prod partition_pos)
open Mettapedia.ProbabilityTheory.ConditionalMoments (cond_prod_rectangle integral_cond_mul
  covariance_eq_replica_integral)
open _root_.ProbabilityTheory (covariance covariance_eq_sub)
open Mettapedia.ProbabilityTheory.ReplicaSwitching (orient measurePreserving_orient)
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)

variable {n j : ℕ}

/-- A free root fails if either of its two group values fails the chart. -/
def badMask (P : Finset (NoiseIndex n j)) (r : ℝ) (x : NoiseConfig n j × NoiseConfig n j) :
    Finset (NoiseIndex n j) :=
  Pᶜ.filter (fun i => x.1 i ∉ chartBall r ∨ x.2 i ∉ chartBall r)

@[simp] theorem mem_badMask {P : Finset (NoiseIndex n j)} {r : ℝ}
    {x : NoiseConfig n j × NoiseConfig n j} {i : NoiseIndex n j} :
    i ∈ badMask P r x ↔ i ∉ P ∧ (x.1 i ∉ chartBall r ∨ x.2 i ∉ chartBall r) := by
  simp only [badMask, mem_filter, mem_compl]

theorem measurableSet_badMask {P B : Finset (NoiseIndex n j)} {r : ℝ} (hrπ : r ≤ Real.pi) :
    MeasurableSet {x : NoiseConfig n j × NoiseConfig n j | badMask P r x = B} := by
  rw [show {x : NoiseConfig n j × NoiseConfig n j | badMask P r x = B} =
      ⋂ i, {x : NoiseConfig n j × NoiseConfig n j | i ∈ badMask P r x ↔ i ∈ B} by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff]]
  apply MeasurableSet.iInter
  intro i
  have hbad : MeasurableSet {x : NoiseConfig n j × NoiseConfig n j | i ∈ badMask P r x} := by
    by_cases h : i ∈ P
    · simp [h]
    · simp only [mem_badMask, h, not_false_eq_true, true_and]
      exact ((measurableSet_chartBall hrπ).compl.preimage ((measurable_pi_apply i).comp measurable_fst)).union
        ((measurableSet_chartBall hrπ).compl.preimage ((measurable_pi_apply i).comp measurable_snd))
  by_cases hi : i ∈ B
  · simpa only [hi, iff_true] using hbad
  · simpa only [Set.compl_ofPred, hi, iff_false] using hbad.compl

abbrev Exterior (D : Finset (NoiseIndex n j)) := {i : NoiseIndex n j // i ∉ D} → SU2 × SU2

/-- Extend the exterior pair by the identity on the free interior of the
chosen cavity. The interior values are supplied separately in the integral. -/
def exteriorFields (D : Finset (NoiseIndex n j)) (b : Exterior D) : NoiseConfig n j × NoiseConfig n j :=
  (WilsonPinnedIntegral.fill D 1 (fun i => (b i).1),
   WilsonPinnedIntegral.fill D 1 (fun i => (b i).2))

private theorem continuous_exteriorFields (D : Finset (NoiseIndex n j)) :
    Continuous (exteriorFields D) := by
  apply Continuous.prodMk
  all_goals
    apply continuous_pi
    intro i
    simp only [WilsonPinnedIntegral.fill]
    split_ifs <;> fun_prop

/-- The exterior pattern ignores original pins and the integrated roots. -/
def exteriorBadMask (P D : Finset (NoiseIndex n j)) (r : ℝ) (b : Exterior D) : Finset (NoiseIndex n j) :=
  badMask (P ∪ D) r (exteriorFields D b)

private def pinReference (P : Finset (NoiseIndex n j)) (ξ : NoiseConfig n j) (i : NoiseIndex n j) :
    Measure SU2 := if i ∈ P then Measure.dirac (ξ i) else volume

private instance pinReference_probability (P : Finset (NoiseIndex n j)) (ξ : NoiseConfig n j)
    (i : NoiseIndex n j) : IsProbabilityMeasure (pinReference P ξ i) := by
  unfold pinReference
  split_ifs <;> infer_instance

/-- The exterior reference is still independent across coordinates.
Originally pinned coordinates have the two identical Dirac factors. -/
def exteriorReference (P D : Finset (NoiseIndex n j)) (ξ : NoiseConfig n j) : Measure (Exterior D) :=
  Measure.pi (fun i => (pinReference P ξ i.val).prod (pinReference P ξ i.val))

private def assemble (D : Finset (NoiseIndex n j)) (b : Exterior D) (u : (D → SU2) × (D → SU2)) :
    NoiseConfig n j × NoiseConfig n j :=
  (Function.updateFinset (exteriorFields D b).1 D u.1,
   Function.updateFinset (exteriorFields D b).2 D u.2)

private def splitEquiv (D : Finset (NoiseIndex n j)) :
    (Exterior D × ((D → SU2) × (D → SU2))) ≃ᵐ (NoiseConfig n j × NoiseConfig n j) :=
  ((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.arrowProdEquivProdArrow SU2 SU2 D).symm).trans
    (MeasurableEquiv.prodComm.trans
      ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : NoiseIndex n j => SU2 × SU2) (· ∈ D)).symm.trans
        (MeasurableEquiv.arrowProdEquivProdArrow SU2 SU2 (NoiseIndex n j))))

private theorem splitEquiv_apply (D : Finset (NoiseIndex n j)) (b : Exterior D)
    (u : (D → SU2) × (D → SU2)) : splitEquiv D (b,u) = assemble D b u := by
  apply Prod.ext <;> funext i
  · change (if h : i ∈ D then (u.1 ⟨i,h⟩,u.2 ⟨i,h⟩) else b ⟨i,h⟩).1 =
      Function.updateFinset (exteriorFields D b).1 D u.1 i
    by_cases hi : i ∈ D <;> simp [hi, exteriorFields, WilsonPinnedIntegral.fill, Function.updateFinset]
  · change (if h : i ∈ D then (u.1 ⟨i,h⟩,u.2 ⟨i,h⟩) else b ⟨i,h⟩).2 =
      Function.updateFinset (exteriorFields D b).2 D u.2 i
    by_cases hi : i ∈ D <;> simp [hi, exteriorFields, WilsonPinnedIntegral.fill, Function.updateFinset]

private theorem measurePreserving_splitEquiv (P D : Finset (NoiseIndex n j)) (hDP : Disjoint D P)
    (ξ : NoiseConfig n j) :
    MeasurePreserving (splitEquiv D)
      ((exteriorReference P D ξ).prod ((volume : Measure (D → SU2)).prod volume))
      ((Measure.pi (pinReference P ξ)).prod (Measure.pi (pinReference P ξ))) := by
  let ν := pinReference P ξ
  let νD := Measure.pi (fun _ : D => (volume : Measure SU2).prod (volume : Measure SU2))
  let O := exteriorReference P D ξ
  let _ : IsProbabilityMeasure O := by unfold O exteriorReference; infer_instance
  have hd : (fun i : D => (ν i.val).prod (ν i.val)) = fun _ => (volume : Measure SU2).prod volume := by
    funext i
    have hi : i.val ∉ P := fun h => Finset.disjoint_left.mp hDP i.property h
    simp only [ν, pinReference, hi, ite_false]
  have hm : MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : NoiseIndex n j => SU2 × SU2) (· ∈ D)).symm
      (νD.prod O) (Measure.pi (fun i => (ν i).prod (ν i))) := by
    unfold νD
    rw [← hd]
    have hf : (Subtype.fintype (· ∈ D) : Fintype D) = Finset.Subtype.fintype D :=
      Subsingleton.elim _ _
    have hh := (measurePreserving_piEquivPiSubtypeProd (fun i => (ν i).prod (ν i)) (· ∈ D)).symm
    rw [hf] at hh
    exact hh
  have hD :
      MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow SU2 SU2 D).symm
        ((volume : Measure (D → SU2)).prod volume) νD := by
    rw [MeasureTheory.volume_pi]
    exact (measurePreserving_arrowProdEquivProdArrow SU2 SU2 D (fun _ => volume) (fun _ => volume)).symm
  have h₁ : MeasurePreserving ((MeasurableEquiv.refl (Exterior D)).prodCongr
      (MeasurableEquiv.arrowProdEquivProdArrow SU2 SU2 D).symm)
      (O.prod ((volume : Measure (D → SU2)).prod volume)) (O.prod νD) :=
    (MeasurePreserving.id O).prod hD
  have h₂ : MeasurePreserving (MeasurableEquiv.prodComm : Exterior D × (D → SU2 × SU2) ≃ᵐ
      (D → SU2 × SU2) × Exterior D) (O.prod νD) (νD.prod O) :=
    Measure.measurePreserving_swap
  exact h₁.trans (h₂.trans (hm.trans (measurePreserving_arrowProdEquivProdArrow SU2 SU2 _ ν ν)))

private theorem badMask_assemble_iff (P B D : Finset (NoiseIndex n j)) (r : ℝ)
    (hDP : Disjoint D P) (hDB : Disjoint D B) (b : Exterior D) (u : (D → SU2) × (D → SU2)) :
    badMask P r (assemble D b u) = B ↔
      exteriorBadMask P D r b = B ∧ u ∈ (chartEvent univ r ×ˢ chartEvent univ r) := by
  have hout (i : NoiseIndex n j) (hi : i ∉ D) :
      i ∈ badMask P r (assemble D b u) ↔ i ∈ exteriorBadMask P D r b := by
    simp only [exteriorBadMask, mem_badMask, assemble, Function.updateFinset,
      mem_union, hi, or_false, dite_false]
  have hin (i : D) :
      i.val ∈ badMask P r (assemble D b u) ↔
        u.1 i ∉ chartBall r ∨ u.2 i ∉ chartBall r := by
    have hi : i.val ∉ P := fun h => Finset.disjoint_left.mp hDP i.property h
    simp only [mem_badMask, hi, not_false_eq_true, true_and, assemble, Function.updateFinset,
      dite_eq_left i.property]
  constructor
  · intro h
    constructor
    · ext i
      by_cases hi : i ∈ D
      · have hB : i ∉ B := fun h => Finset.disjoint_left.mp hDB hi h
        simp [exteriorBadMask, hi, hB]
      · rw [← hout i hi, h]
    · have hg (i : D) : u.1 i ∈ chartBall r ∧ u.2 i ∈ chartBall r := by
        have hi : i.val ∉ badMask P r (assemble D b u) :=
          fun hi => Finset.disjoint_left.mp hDB i.property (h ▸ hi)
        rw [hin, not_or, not_not, not_not] at hi
        exact hi
      exact ⟨fun i _ => (hg i).1, fun i _ => (hg i).2⟩
  · rintro ⟨hB,hg₁,hg₂⟩
    ext i
    by_cases hi : i ∈ D
    · have hn : i ∉ B := fun h => Finset.disjoint_left.mp hDB hi h
      rw [hin ⟨i,hi⟩]
      simp only [hg₁ ⟨i,hi⟩ (mem_univ _), hg₂ ⟨i,hi⟩ (mem_univ _), not_true_eq_false,
        or_self, hn]
    · rw [hout i hi, hB]

private theorem cap_cond_eq {D : Finset (NoiseIndex n j)} {r : ℝ} (hrπ : r ≤ Real.pi) :
    _root_.ProbabilityTheory.cond (volume : Measure (D → SU2)) (chartEvent univ r) =
      Measure.pi (fun _ : D => smallHaar r) := by
  rw [cond_volume_chartEvent univ hrπ]
  simp only [mem_univ, ite_true]

private theorem cap_partition (β α : ℝ) (V : Field n) (D : Finset (NoiseIndex n j))
    (ξ : NoiseConfig n j) {r : ℝ} (hr : 0 < r) (hrπ : r ≤ Real.pi) :
    let ν := Measure.pi (fun _ : D => smallHaar r)
    (∫ u, regionWeight n j β α V D ξ u ∂ν) =
      Real.exp (-exteriorCost β α V D ξ + regionalLogPartition β α V D ν ξ) := by
  intro ν
  let _ := smallHaar_probability hr hrπ
  have hZ := partition_pos ν (interactingWeight β α V D ξ) (interactingWeight_pos β α V D ξ)
  rw [Real.exp_add]
  change _ = Real.exp (-exteriorCost β α V D ξ) *
    Real.exp (Real.log (∫ u, interactingWeight β α V D ξ u ∂ν))
  rw [Real.exp_log hZ, ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ (fun u => by
    change _ = Real.exp (-exteriorCost β α V D ξ) *
      (Real.exp (exteriorCost β α V D ξ) * regionWeight n j β α V D ξ u)
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul])

/-- The exterior factor contains the literal two regional partitions and
the interactions missing the integrated cavity. -/
def exteriorWeight (β α : ℝ) (V : Field n) (D : Finset (NoiseIndex n j)) (r : ℝ)
    (b : Exterior D) : ℝ :=
  let x := exteriorFields D b
  let ν := Measure.pi (fun _ : D => smallHaar r)
  Real.exp (-exteriorCost β α V D x.1 - exteriorCost β α V D x.2 +
    regionalLogPartition β α V D ν x.1 + regionalLogPartition β α V D ν x.2)

/-- Integrate the two regular interiors against their actual normalized laws. -/
def interiorMean (β α : ℝ) (V : Field n) (D : Finset (NoiseIndex n j)) (r : ℝ)
    (F : NoiseConfig n j × NoiseConfig n j → ℝ) (b : Exterior D) : ℝ :=
  let x := exteriorFields D b
  ∫ u, F (assemble D b u) ∂
    (regionLaw n j β α (smallHaar r) V D x.1).prod (regionLaw n j β α (smallHaar r) V D x.2)

private theorem interior_integral (β α : ℝ) (V : Field n) (D : Finset (NoiseIndex n j))
    {r : ℝ} (hr : 0 < r) (hrπ : r ≤ Real.pi)
    (F : NoiseConfig n j × NoiseConfig n j → ℝ) (b : Exterior D) :
    let W := fixedWeight n j β α V
    let C := chartEvent (univ : Finset D) r
    let ν := (volume : Measure (D → SU2))
    (∫ u in C ×ˢ C, W (assemble D b u).1 * W (assemble D b u).2 * F (assemble D b u)
      ∂ν.prod ν) =
      (ν.real C)^2 * exteriorWeight β α V D r b * interiorMean β α V D r F b := by
  intro W C ν
  let νc := Measure.pi (fun _ : D => smallHaar r)
  let _ := smallHaar_probability hr hrπ
  let x := exteriorFields D b
  let A := regionWeight n j β α V D x.1
  let B := regionWeight n j β α V D x.2
  have hC : MeasurableSet C := measurableSet_chartEvent univ hrπ
  have hc : _root_.ProbabilityTheory.cond ν C = νc := cap_cond_eq hrπ
  have hm : (ν.prod ν).real (C ×ˢ C) = (ν.real C)^2 := by
    rw [Measure.real, Measure.prod_prod, ENNReal.toReal_mul, pow_two]
    rfl
  rw [← integral_cond_mul (hC.prod hC), cond_prod_rectangle ν ν C C, hc, hm]
  change (ν.real C)^2 * (∫ u, A u.1 * B u.2 * F (assemble D b u) ∂νc.prod νc) = _
  have hI := integral_normalizedLaw_prod νc νc A B
    (regionWeight_pos n j β α V D x.1) (regionWeight_pos n j β α V D x.2)
    (fun u => F (assemble D b u))
  have hZ : (∫ u, A u ∂νc) * (∫ u, B u ∂νc) = exteriorWeight β α V D r b := by
    dsimp only [A, B]
    rw [cap_partition β α V D x.1 hr hrπ, cap_partition β α V D x.2 hr hrπ, ← Real.exp_add]
    unfold exteriorWeight
    congr 1
    ring
  change interiorMean β α V D r F b = _ at hI
  have hp : 0 < exteriorWeight β α V D r b := Real.exp_pos _
  rw [hZ, eq_div_iff hp.ne'] at hI
  rw [← hI]
  ring

/-- For each realized pair mask, integrate the chosen good interior while
retaining the exact exterior event and the original squared normalizer. -/
theorem setIntegral_pinnedPair_badMask (β α : ℝ) (V : Field n)
    (P B D : Finset (NoiseIndex n j)) (hDP : Disjoint D P) (hDB : Disjoint D B)
    (ξ : NoiseConfig n j) {r : ℝ} (hr : 0 < r) (hrπ : r ≤ Real.pi)
    (F : NoiseConfig n j × NoiseConfig n j → ℝ) (hF : Measurable F)
    {M : ℝ} (hM : ∀ x, ‖F x‖ ≤ M) :
    let μ := pinnedLaw n j β α V P ξ
    let W := fixedWeight n j β α V
    let Z := ∫ x, W x ∂Measure.pi (pinReference P ξ)
    let a := (volume : Measure (D → SU2)).real (chartEvent univ r)
    (∫ x in {x | badMask P r x = B}, F x ∂μ.prod μ) =
      (a^2 / Z^2) * ∫ b in {b | exteriorBadMask P D r b = B},
        exteriorWeight β α V D r b * interiorMean β α V D r F b ∂exteriorReference P D ξ := by
  intro μ W Z a
  let ν := Measure.pi (pinReference P ξ)
  let O := exteriorReference P D ξ
  let _ : IsProbabilityMeasure O := by unfold O exteriorReference; infer_instance
  let τ := (volume : Measure (D → SU2)).prod (volume : Measure (D → SU2))
  let S := {x : NoiseConfig n j × NoiseConfig n j | badMask P r x = B}
  let T := {b : Exterior D | exteriorBadMask P D r b = B}
  let C := chartEvent (univ : Finset D) r ×ˢ chartEvent (univ : Finset D) r
  let K (x : NoiseConfig n j × NoiseConfig n j) := W x.1 * W x.2 * S.indicator F x
  have hS : MeasurableSet S := measurableSet_badMask hrπ
  have hT : MeasurableSet T := (measurableSet_badMask hrπ).preimage (continuous_exteriorFields D).measurable
  have hC : MeasurableSet C := (measurableSet_chartEvent univ hrπ).prod (measurableSet_chartEvent univ hrπ)
  have hbound : ∀ᵐ x ∂ν.prod ν, ‖S.indicator F x‖ ≤ M := ae_of_all _ (fun x => by
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]; exact hM x
    · rw [Set.indicator_of_notMem hx, norm_zero]; exact (norm_nonneg (F x)).trans (hM x))
  have hi : Integrable K (ν.prod ν) :=
    (integrable_continuous_fun _ (by fun_prop : Continuous (fun x : NoiseConfig n j × NoiseConfig n j =>
      W x.1 * W x.2))).mul_bdd (hF.indicator hS).aestronglyMeasurable
      hbound
  have hp := measurePreserving_splitEquiv P D hDP ξ
  have hI := integral_normalizedLaw_prod ν ν W W
    (fixedWeight_pos n j β α V) (fixedWeight_pos n j β α V) (S.indicator F)
  change (∫ x,S.indicator F x ∂μ.prod μ) = (∫ x,K x ∂ν.prod ν)/(Z*Z) at hI
  rw [← integral_indicator hS, hI, ← hp.integral_comp' K]
  have hKi : Integrable (fun p => K (splitEquiv D p)) (O.prod τ) := hp.integrable_comp_of_integrable hi
  rw [integral_prod (fun p => K (splitEquiv D p)) hKi]
  have he (b : Exterior D) :
      (∫ u, K (splitEquiv D (b,u)) ∂τ) =
        T.indicator (fun b => a^2 * (exteriorWeight β α V D r b * interiorMean β α V D r F b)) b := by
    have hsplit (u : (D → SU2) × (D → SU2)) :
        splitEquiv D (b,u) ∈ S ↔ b ∈ T ∧ u ∈ C := by
      rw [splitEquiv_apply]
      exact badMask_assemble_iff P B D r hDP hDB b u
    by_cases hb : b ∈ T
    · rw [Set.indicator_of_mem hb]
      have hu (u : (D → SU2) × (D → SU2)) : K (splitEquiv D (b,u)) =
          C.indicator (fun u => W (assemble D b u).1 * W (assemble D b u).2 * F (assemble D b u)) u := by
        by_cases hu : u ∈ C
        · dsimp only [K]
          rw [Set.indicator_of_mem ((hsplit u).mpr ⟨hb,hu⟩), Set.indicator_of_mem hu, splitEquiv_apply]
        · simp only [K, Set.indicator_of_notMem (fun h => hu ((hsplit u).mp h).2),
            Set.indicator_of_notMem hu, mul_zero]
      simp_rw [hu]
      rw [integral_indicator hC, interior_integral β α V D hr hrπ F b]
      exact mul_assoc _ _ _
    · have hu (u : (D → SU2) × (D → SU2)) : K (splitEquiv D (b,u)) = 0 := by
        simp only [K, Set.indicator_of_notMem (fun h => hb ((hsplit u).mp h).1), mul_zero]
      simp only [hu, integral_zero, Set.indicator_of_notMem hb]
  simp_rw [he]
  rw [integral_indicator hT, integral_const_mul, pow_two]
  ring

/-- Recover the full replica integral by summing the exact pattern
integrals. The choice of good cavity may vary with the realized mask. -/
theorem integral_pinnedPair_eq_sum (β α : ℝ) (V : Field n)
    (P : Finset (NoiseIndex n j)) (D : Finset (NoiseIndex n j) → Finset (NoiseIndex n j))
    (hDP : ∀ B, Disjoint (D B) P) (hDB : ∀ B, Disjoint (D B) B)
    (ξ : NoiseConfig n j) {r : ℝ} (hr : 0 < r) (hrπ : r ≤ Real.pi)
    (F : NoiseConfig n j × NoiseConfig n j → ℝ) (hF : Measurable F)
    {M : ℝ} (hM : ∀ x, ‖F x‖ ≤ M) :
    let μ := pinnedLaw n j β α V P ξ
    let Z := ∫ x, fixedWeight n j β α V x ∂Measure.pi (pinReference P ξ)
    let a (B : Finset (NoiseIndex n j)) := (volume : Measure (D B → SU2)).real (chartEvent univ r)
    (∫ x,F x ∂μ.prod μ) =
      ∑ B : Finset (NoiseIndex n j), (a B^2 / Z^2) *
        ∫ b in {b | exteriorBadMask P (D B) r b = B},
          exteriorWeight β α V (D B) r b * interiorMean β α V (D B) r F b
            ∂exteriorReference P (D B) ξ := by
  intro μ Z a
  let _ : IsProbabilityMeasure μ := WilsonHistoryCollarConcentration.pinnedLaw_probability n j β α V P ξ
  let S (B : Finset (NoiseIndex n j)) := {x : NoiseConfig n j × NoiseConfig n j | badMask P r x = B}
  have hU : (⋃ B, S B) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨badMask P r x,rfl⟩
  have hd : Pairwise (Function.onFun Disjoint S) := by
    intro B B' hne
    rw [Function.onFun, Set.disjoint_left]
    exact fun x h h' => hne (h.symm.trans h')
  have hi : Integrable F (μ.prod μ) := (integrable_const M).mono' hF.aestronglyMeasurable (ae_of_all _ hM)
  calc
    _ = ∫ x in ⋃ B, S B, F x ∂μ.prod μ := by rw [hU, Measure.restrict_univ]
    _ = ∑ B, ∫ x in S B, F x ∂μ.prod μ :=
      integral_iUnion_fintype (fun _ => measurableSet_badMask hrπ) hd (fun _ => hi.integrableOn)
    _ = _ := sum_congr rfl (fun B _ =>
      setIntegral_pinnedPair_badMask β α V P B (D B) (hDP B) (hDB B) ξ hr hrπ F hF hM)

private theorem integral_pairDifference {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F G : X → ℝ} {F' G' : Y → ℝ}
    (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) (hF' : MemLp F' 2 ν) (hG' : MemLp G' 2 ν) :
    (∫ p : X × Y, (F p.1-F' p.2)*(G p.1-G' p.2) ∂μ.prod ν) =
      covariance F G μ + covariance F' G' ν +
        ((∫ x,F x ∂μ)-(∫ y,F' y ∂ν))*((∫ x,G x ∂μ)-(∫ y,G' y ∂ν)) := by
  have hf₁ := hF.comp_measurePreserving (measurePreserving_fst (μ := μ) (ν := ν))
  have hf₂ := hF'.comp_measurePreserving (measurePreserving_snd (μ := μ) (ν := ν))
  have hg₁ := hG.comp_measurePreserving (measurePreserving_fst (μ := μ) (ν := ν))
  have hg₂ := hG'.comp_measurePreserving (measurePreserving_snd (μ := μ) (ν := ν))
  have h₁₁ := hf₁.integrable_mul hg₁
  have h₁₂ := hf₁.integrable_mul hg₂
  have h₂₁ := hf₂.integrable_mul hg₁
  have h₂₂ := hf₂.integrable_mul hg₂
  have he : (∫ p : X × Y, (F p.1-F' p.2)*(G p.1-G' p.2) ∂μ.prod ν) =
      (∫ p : X × Y, F p.1*G p.1 ∂μ.prod ν) - (∫ p : X × Y, F p.1*G' p.2 ∂μ.prod ν) -
        (∫ p : X × Y, F' p.2*G p.1 ∂μ.prod ν) + (∫ p : X × Y, F' p.2*G' p.2 ∂μ.prod ν) := by
    rw [show (fun p : X × Y => (F p.1-F' p.2)*(G p.1-G' p.2)) =
        (fun p => F p.1*G p.1-F p.1*G' p.2-F' p.2*G p.1+F' p.2*G' p.2) by funext p; ring,
      integral_add, integral_sub, integral_sub]
    · exact h₁₁
    · exact h₁₂
    · exact h₁₁.sub h₁₂
    · exact h₂₁
    · exact (h₁₁.sub h₁₂).sub h₂₁
    · exact h₂₂
  rw [he, covariance_eq_sub hF hG,
    covariance_eq_sub hF' hG', integral_fun_fst (fun x => F x*G x),
    integral_fun_snd (fun y => F' y*G' y),
    integral_prod_mul, show (fun p : X × Y => F' p.2*G p.1) =
      (fun p => G p.1*F' p.2) by funext p; exact mul_comm _ _, integral_prod_mul]
  simp only [Pi.mul_apply, probReal_univ, one_smul]
  ring

/-- On each exterior pair, the two regional covariances and the paired
mean differences are the entire interior contribution. -/
theorem interiorMean_pairDifference (β α : ℝ) (V : Field n)
    (D : Finset (NoiseIndex n j)) {r : ℝ} (hr : 0 < r) (hrπ : r ≤ Real.pi)
    (F G : NoiseConfig n j → ℝ) (hF : Measurable F) (hG : Measurable G)
    {A B : ℝ} (hA : ∀ x, ‖F x‖ ≤ A) (hB : ∀ x, ‖G x‖ ≤ B) (b : Exterior D) :
    let x := exteriorFields D b
    let ν₁ := regionLaw n j β α (smallHaar r) V D x.1
    let ν₂ := regionLaw n j β α (smallHaar r) V D x.2
    let F₁ := F ∘ Function.updateFinset x.1 D
    let F₂ := F ∘ Function.updateFinset x.2 D
    let G₁ := G ∘ Function.updateFinset x.1 D
    let G₂ := G ∘ Function.updateFinset x.2 D
    interiorMean β α V D r (fun p => (F p.1-F p.2)*(G p.1-G p.2)) b =
      covariance F₁ G₁ ν₁ + covariance F₂ G₂ ν₂ +
        ((∫ u,F₁ u ∂ν₁)-(∫ u,F₂ u ∂ν₂))*((∫ u,G₁ u ∂ν₁)-(∫ u,G₂ u ∂ν₂)) := by
  intro x ν₁ ν₂ F₁ F₂ G₁ G₂
  let _ := smallHaar_probability hr hrπ
  let _ : IsProbabilityMeasure ν₁ := regionLaw_probability n j β α (smallHaar r) V D x.1
  let _ : IsProbabilityMeasure ν₂ := regionLaw_probability n j β α (smallHaar r) V D x.2
  have hp (ν : Measure (D → SU2)) [IsProbabilityMeasure ν]
      (L : NoiseConfig n j → ℝ) (hm : Measurable L) {M : ℝ} (hM : ∀ x, ‖L x‖ ≤ M)
      (ζ : NoiseConfig n j) : MemLp (L ∘ Function.updateFinset ζ D) 2 ν :=
    MemLp.of_bound (hm.comp (WilsonPinnedIntegral.continuous_updateFinset ζ D).measurable).aestronglyMeasurable
      M (ae_of_all _ (fun u => hM (Function.updateFinset ζ D u)))
  exact integral_pairDifference ν₁ ν₂
    (hp ν₁ F hF hA x.1) (hp ν₁ G hG hB x.1) (hp ν₂ F hF hA x.2) (hp ν₂ G hG hB x.2)

/-- The full-Haar covariance has the exact finite pattern formula with
the original normalization and regular interior contributions. -/
theorem covariance_pinnedLaw_eq_sum (β α : ℝ) (V : Field n)
    (P : Finset (NoiseIndex n j)) (D : Finset (NoiseIndex n j) → Finset (NoiseIndex n j))
    (hDP : ∀ B, Disjoint (D B) P) (hDB : ∀ B, Disjoint (D B) B)
    (ξ : NoiseConfig n j) {r : ℝ} (hr : 0 < r) (hrπ : r ≤ Real.pi)
    (F G : NoiseConfig n j → ℝ) (hF : Measurable F) (hG : Measurable G)
    {A B : ℝ} (hA : ∀ x, ‖F x‖ ≤ A) (hB : ∀ x, ‖G x‖ ≤ B) :
    let μ := pinnedLaw n j β α V P ξ
    let Z := ∫ x, fixedWeight n j β α V x ∂Measure.pi (pinReference P ξ)
    let a (B : Finset (NoiseIndex n j)) := (volume : Measure (D B → SU2)).real (chartEvent univ r)
    let K := fun p : NoiseConfig n j × NoiseConfig n j => (F p.1-F p.2)*(G p.1-G p.2)
    covariance F G μ =
      (1/2:ℝ) * ∑ B : Finset (NoiseIndex n j), (a B^2 / Z^2) *
        ∫ b in {b | exteriorBadMask P (D B) r b = B},
          exteriorWeight β α V (D B) r b * interiorMean β α V (D B) r K b
            ∂exteriorReference P (D B) ξ := by
  intro μ Z a K
  let _ : IsProbabilityMeasure μ := WilsonHistoryCollarConcentration.pinnedLaw_probability n j β α V P ξ
  rw [covariance_eq_replica_integral μ (MemLp.of_bound hF.aestronglyMeasurable A (ae_of_all _ hA))
    (MemLp.of_bound hG.aestronglyMeasurable B (ae_of_all _ hB))]
  have hK : Measurable K := ((hF.comp measurable_fst).sub (hF.comp measurable_snd)).mul
    ((hG.comp measurable_fst).sub (hG.comp measurable_snd))
  have hb (p : NoiseConfig n j × NoiseConfig n j) : ‖K p‖ ≤ (2*A)*(2*B) := by
    dsimp only [K]
    rw [norm_mul]
    exact mul_le_mul ((norm_sub_le _ _).trans (by linarith only [hA p.1,hA p.2]))
      ((norm_sub_le _ _).trans (by linarith only [hB p.1,hB p.2])) (norm_nonneg _)
      (mul_nonneg (by norm_num) ((norm_nonneg (F p.1)).trans (hA p.1)))
  exact congrArg ((1/2:ℝ)*·) (integral_pinnedPair_eq_sum β α V P D hDP hDB ξ hr hrπ K hK hb)

/-- The cavity excludes the original pins and every factor that sees
a chart failure, along with the failed roots themselves. -/
def goodInterior (P B : Finset (NoiseIndex n j)) : Finset (NoiseIndex n j) :=
  (P ∪ collar n j B)ᶜ

theorem goodInterior_disjoint_pins (P B : Finset (NoiseIndex n j)) : Disjoint (goodInterior P B) P := by
  rw [Finset.disjoint_left]
  intro i hi hp
  exact (mem_compl.mp hi) (mem_union_left _ hp)

theorem goodInterior_disjoint_bad (P B : Finset (NoiseIndex n j)) : Disjoint (goodInterior P B) B := by
  rw [Finset.disjoint_left]
  intro i hi hb
  exact (mem_compl.mp hi) (mem_union_right _ ((subset_collar n j B) hb))

theorem touching_goodInterior_disjoint_bad (P B : Finset (NoiseIndex n j)) :
    Disjoint (touching n j (goodInterior P B)) (touching n j B) := by
  rw [Finset.disjoint_left]
  intro f hd hb
  obtain ⟨i,hi⟩ := (mem_filter.mp hd).2
  obtain ⟨hs,hi⟩ := mem_inter.mp hi
  have hcollar : i ∈ collar n j B := mem_union_right _ (mem_biUnion.mpr ⟨f,hb,hs⟩)
  exact (mem_compl.mp hi) (mem_union_right _ hcollar)

/-- A component orientation preserves the original exterior Haar and
Dirac reference. Both coordinates of a pinned pair use the same pin. -/
theorem measurePreserving_exterior_orient {C : Type*}
    (P D : Finset (NoiseIndex n j)) (ξ : NoiseConfig n j)
    (c : {i : NoiseIndex n j // i ∉ D} → C) (σ : C → Bool) :
    MeasurePreserving (orient c σ) (exteriorReference P D ξ) (exteriorReference P D ξ) :=
  measurePreserving_orient (fun i : {i : NoiseIndex n j // i ∉ D} => pinReference P ξ i.val) c σ

theorem exteriorBadMask_orient {C : Type*} (P D : Finset (NoiseIndex n j)) (r : ℝ)
    (c : {i : NoiseIndex n j // i ∉ D} → C) (σ : C → Bool) (b : Exterior D) :
    exteriorBadMask P D r (orient c σ b) = exteriorBadMask P D r b := by
  ext i
  by_cases hi : i ∈ D
  · simp [exteriorBadMask, hi]
  · cases h : σ (c ⟨i,hi⟩) <;>
      simp [exteriorBadMask, exteriorFields, WilsonPinnedIntegral.fill, hi, orient, h, or_comm]

private theorem ae_exterior_pins (P D : Finset (NoiseIndex n j)) (ξ : NoiseConfig n j) :
    ∀ᵐ b ∂exteriorReference P D ξ, ∀ i : {i : NoiseIndex n j // i ∉ D},
      i.val ∈ P → b i = (ξ i.val, ξ i.val) := by
  apply ae_all_iff.mpr
  intro i
  by_cases hi : i.val ∈ P
  · let ν (i : {i : NoiseIndex n j // i ∉ D}) := (pinReference P ξ i.val).prod (pinReference P ξ i.val)
    have h : ∀ᵐ u ∂ν i, u = (ξ i.val, ξ i.val) := by
      rw [show ν i = Measure.dirac (ξ i.val, ξ i.val) by
        simp only [ν, pinReference, hi, ite_true, Measure.dirac_prod_dirac]]
      simp [ae_dirac_eq]
    filter_upwards [(measurePreserving_eval ν i).quasiMeasurePreserving.ae h] with b hb _
    exact hb
  · exact ae_of_all _ (fun _ h => (hi h).elim)

/-- If every exterior-only factor uses a single orientation on its
unpinned support, its two-copy cost is unchanged almost everywhere.
Pinned roots have identical values in the two replicas. -/
theorem ae_exteriorCost_pair_orient {C : Type*} (β α : ℝ) (V : Field n)
    (P D : Finset (NoiseIndex n j)) (ξ : NoiseConfig n j)
    (c : {i : NoiseIndex n j // i ∉ D} → C) (σ : C → Bool)
    (hc : ∀ f ∉ touching n j D, ∀ i k : {i : NoiseIndex n j // i ∉ D},
      i.val ∈ factorSupport n j f → k.val ∈ factorSupport n j f →
      i.val ∉ P → k.val ∉ P → c i = c k) :
    ∀ᵐ b ∂exteriorReference P D ξ,
      let x := exteriorFields D b
      let y := exteriorFields D (orient c σ b)
      exteriorCost β α V D y.1 + exteriorCost β α V D y.2 =
        exteriorCost β α V D x.1 + exteriorCost β α V D x.2 := by
  filter_upwards [ae_exterior_pins P D ξ] with b hb
  dsimp only
  unfold exteriorCost
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro f hf
  have hf' := mem_compl.mp hf
  have hd (i : NoiseIndex n j) (hi : i ∈ factorSupport n j f) : i ∉ D := by
    intro h
    exact hf' (mem_filter.mpr ⟨mem_univ _, ⟨i,mem_inter.mpr ⟨hi,h⟩⟩⟩)
  by_cases hu : ∃ i : {i : NoiseIndex n j // i ∉ D}, i.val ∈ factorSupport n j f ∧ i.val ∉ P
  · obtain ⟨i,hi,hip⟩ := hu
    have hswap (k : NoiseIndex n j) (hk : k ∈ factorSupport n j f) :
        orient c σ b ⟨k,hd k hk⟩ =
          if σ (c i) then (b ⟨k,hd k hk⟩).swap else b ⟨k,hd k hk⟩ := by
      by_cases hp : k ∈ P
      · rw [orient, hb ⟨k,hd k hk⟩ hp]
        split_ifs <;> rfl
      · rw [orient, hc f hf' ⟨k,hd k hk⟩ i hk hi hp hip]
    cases hσ : σ (c i)
    · congr 1 <;> apply factorValue_depends n j β α V f <;> intro k hk
      all_goals
        simp only [exteriorFields, WilsonPinnedIntegral.fill, dite_eq_right (hd k hk), hswap k hk,
          hσ, Bool.false_eq_true, ite_false]
    · rw [add_comm]
      congr 1 <;> apply factorValue_depends n j β α V f <;> intro k hk
      all_goals
        simp only [exteriorFields, WilsonPinnedIntegral.fill, dite_eq_right (hd k hk), hswap k hk,
          hσ, ↓reduceIte, Prod.swap]
  · congr 1 <;> apply factorValue_depends n j β α V f <;> intro k hk
    all_goals
      have hp : k ∈ P := by
        by_contra! h
        exact hu ⟨⟨k,hd k hk⟩,hk,h⟩
      simp only [exteriorFields, WilsonPinnedIntegral.fill, dite_eq_right (hd k hk),
        orient, hb ⟨k,hd k hk⟩ hp]
      split_ifs <;> rfl

private theorem exists_badAnchor (B : Finset (NoiseIndex n j)) (i : NoiseIndex n j)
    (hi : i ∈ collar n j B) : ∃ k : B, dist (origin n j i) (origin n j k.val) ≤ 4 := by
  rcases mem_union.mp hi with h | h
  · exact ⟨⟨i,h⟩, by simp⟩
  · obtain ⟨f,hf,hi⟩ := mem_biUnion.mp h
    obtain ⟨k,hk⟩ := (mem_filter.mp hf).2
    obtain ⟨hks,hkB⟩ := mem_inter.mp hk
    exact ⟨⟨k,hkB⟩, factorSupport_distance n j f i k hi hks⟩

private theorem mem_collar_of_exterior (P B : Finset (NoiseIndex n j))
    (i : {i : NoiseIndex n j // i ∉ goodInterior P B}) (hi : i.val ∉ P) :
    i.val ∈ collar n j B := by
  have h : i.val ∈ P ∪ collar n j B := by
    simpa only [goodInterior, mem_compl, not_not] using i.property
  exact (mem_union.mp h).resolve_left hi

/-- Each unpinned exterior root has a failed root within one factor
diameter. The witness is chosen from the actual mask. -/
def exteriorAnchor (P B : Finset (NoiseIndex n j))
    (i : {i : NoiseIndex n j // i ∉ goodInterior P B}) (hi : i.val ∉ P) : B :=
  (exists_badAnchor B i.val (mem_collar_of_exterior P B i hi)).choose

theorem exteriorAnchor_distance (P B : Finset (NoiseIndex n j))
    (i : {i : NoiseIndex n j // i ∉ goodInterior P B}) (hi : i.val ∉ P) :
    dist (origin n j i.val) (origin n j (exteriorAnchor P B i hi).val) ≤ 4 :=
  (exists_badAnchor B i.val (mem_collar_of_exterior P B i hi)).choose_spec

/-- Attach each free exterior root to its witness component. The
component of a pinned coordinate has no effect because its values agree. -/
def exteriorComponent (P B : Finset (NoiseIndex n j))
    (i : {i : NoiseIndex n j // i ∉ goodInterior P B}) : Option (shortGraph B).ConnectedComponent :=
  if hi : i.val ∉ P then some ((shortGraph B).connectedComponentMk (exteriorAnchor P B i hi)) else none

/-- The two witnesses of any two free roots in a factor are at
distance at most twelve. Consequently the factor uses one sign. -/
theorem exteriorComponent_eq_of_factor (P B : Finset (NoiseIndex n j))
    (f : FactorIndex n j) (i k : {i : NoiseIndex n j // i ∉ goodInterior P B})
    (hi : i.val ∈ factorSupport n j f) (hk : k.val ∈ factorSupport n j f)
    (hip : i.val ∉ P) (hkp : k.val ∉ P) :
    exteriorComponent P B i = exteriorComponent P B k := by
  let a := exteriorAnchor P B i hip
  let b := exteriorAnchor P B k hkp
  simp only [exteriorComponent, dite_eq_left hip, dite_eq_left hkp, Option.some.injEq]
  by_cases h : a = b
  · exact congrArg (shortGraph B).connectedComponentMk h
  · apply SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
    refine ⟨h, ?_⟩
    have ha := exteriorAnchor_distance P B i hip
    have hb := exteriorAnchor_distance P B k hkp
    have hf := factorSupport_distance n j f i.val k.val hi hk
    have ht := dist_triangle (origin n j a.val) (origin n j i.val) (origin n j b.val)
    have ht' := dist_triangle (origin n j i.val) (origin n j k.val) (origin n j b.val)
    rw [dist_comm (origin n j a.val) (origin n j i.val)] at ht
    exact ht.trans (by dsimp only [a,b] at *; linarith only [ha,hb,hf,ht'])

/-- In the cavity selected by the realized mask, the exterior-only
weight is invariant under the actual witness-component orientations. -/
theorem ae_goodInterior_exteriorCost_orient (β α : ℝ) (V : Field n)
    (P B : Finset (NoiseIndex n j)) (ξ : NoiseConfig n j)
    (σ : Option (shortGraph B).ConnectedComponent → Bool) :
    let D := goodInterior P B
    ∀ᵐ b ∂exteriorReference P D ξ,
      let x := exteriorFields D b
      let y := exteriorFields D (orient (exteriorComponent P B) σ b)
      exteriorCost β α V D y.1 + exteriorCost β α V D y.2 =
        exteriorCost β α V D x.1 + exteriorCost β α V D x.2 :=
  ae_exteriorCost_pair_orient β α V P (goodInterior P B) ξ (exteriorComponent P B) σ
    (fun f _ i k => exteriorComponent_eq_of_factor P B f i k)

end Mettapedia.QuantumTheory.YangMills.WilsonReplicaDisintegration
