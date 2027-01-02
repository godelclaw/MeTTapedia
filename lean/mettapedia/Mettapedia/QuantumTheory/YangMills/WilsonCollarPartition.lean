/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonCollarNormalization
import Mettapedia.ProbabilityTheory.ExponentialTiltEntropy

/-!
# Interacting regional partitions of the Wilson history

The factors with no free root go into the exterior weight. The remaining
partition retains every factor touching the integration region, including
its kernel normalizer. Thermal root and retained-plaquette budgets control
changes of this partition on an actual interaction collar.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

open Finset MeasureTheory
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.WilsonCollarPartition

open StrongCouplingCrossing (Plaquette)
open SU2WilsonBlockPilot (SU2)
open SU2WilsonBlockIntegration (potential potential_bounds)
open SU2WilsonAveragedBlock (Field)
open SU2WilsonAveragedPaths (mean norm_mean_le continuous_mean)
open SU2WilsonAveragedKernel (abs_pairing_le rho continuous_rho rho_pos)
open SU2WilsonAveragedClassical (relativeKernelCost relativeKernelCost_ge)
open SU2WilsonAveragedRooted (rootedSection rootedSection_one continuous_rootedSection mean_referenceLift)
open SU2WilsonAveragedRootedHistory (NoiseIndex NoiseConfig noisePotential)
open SU2WilsonAveragedLaplace (finestField continuous_finestField)
open WilsonDyadicGeometry (doubleIndex scaleIndex)
open SU2WilsonAveragedFixedRoot (fixedCost fixedWeight fixedRootMap fixedRootMap_one
  continuous_fixedRootMap referenceFamily referenceFamily_eq_finest_one)
open SU2WilsonAveragedSmallFieldVariance (groupFinePlaquetteMark)
open SU2WilsonAveragedRegional (KernelIndex kernelFactor FactorIndex factorSupport factorValue
  factorValue_depends fixedCost_eq_sum_factorValue regionWeight regionWeight_pos
  touching collar subset_collar factor_subset_collar card_collar_le collarExterior collarExterior_agrees)
open SU2WilsonAssembly.ScaleTwo (plaquetteAction plaquetteAction_apply)
open WilsonWindingRegionalPayment (relativeKernelCost_aligned)
open WilsonHistoryLocalConfinement
  (upperCostFactor upperCostFactor_pos referenceDebit referenceDebit_le fixedCost_sub_reference_upper)
open SU2WilsonCoordinates (smallHaar smallHaar_probability chartBall measurableSet_chartBall)
open WilsonCollarNormalization (chartEvent chartBall_eq_potential_lt chartPartition chartPartition_eq_cond_product
  cond_volume_chartEvent chartTail region_chartPartition_log_loss_le)
open WilsonBoundaryResponse (logPartition)
open WilsonPinnedIntegral (continuous_updateFinset)
open Mettapedia.ProbabilityTheory.ExponentialTiltEntropy (abs_log_integral_exp_sub_le)

variable {n j : ℕ}

def interactingCost (β α : ℝ) (V : Field n) (D : Finset (NoiseIndex n j))
    (w : NoiseConfig n j) : ℝ :=
  ∑ f ∈ touching n j D, factorValue n j β α V f w

def exteriorCost (β α : ℝ) (V : Field n) (D : Finset (NoiseIndex n j))
    (ξ : NoiseConfig n j) : ℝ :=
  ∑ f ∈ (touching n j D)ᶜ, factorValue n j β α V f ξ

private theorem support_disjoint_of_not_touching (D : Finset (NoiseIndex n j))
    (f : FactorIndex n j) (hf : f ∉ touching n j D) :
    Disjoint (factorSupport n j f) D := by
  apply Finset.disjoint_left.mpr
  intro i hi hD
  exact hf (mem_filter.mpr ⟨mem_univ _, i, mem_inter.mpr ⟨hi,hD⟩⟩)

private theorem continuous_relativeCost {X : Type*} [TopologicalSpace X] (s : ℝ)
    {M : X → ℍ} {U : X → SU2} (hM : Continuous M) (hU : Continuous U) :
    Continuous (fun x => relativeKernelCost s (M x) (U x)) := by
  have hp : Continuous (fun x : X => ((s,M x),U x)) := (continuous_const.prodMk hM).prodMk hU
  have h := continuous_rho.comp hp
  have hρ : Continuous (fun x => rho s (M x) (U x)) := h
  exact (hρ.log (fun _ => (rho_pos _ _ _).ne')).neg.add continuous_const

set_option backward.isDefEq.respectTransparency true in
private theorem continuous_kernelFactor (n : ℕ) (s : ℝ) :
    ∀ j (V : Field n) (f : KernelIndex n j), Continuous (kernelFactor n s j V f) := by
  intro j
  induction j with
  | zero =>
    intro V l
    have hm : Continuous (fun w : NoiseConfig n 0 => mean (rootedSection n V w) l) :=
      (continuous_mean l).comp (continuous_rootedSection n V)
    change Continuous (fun w : NoiseConfig n 0 => relativeKernelCost s (mean (rootedSection n V w) l) (V l))
    exact continuous_relativeCost s hm (continuous_const (y := V l))
  | succ j ih =>
    intro V f
    have hold : Continuous (fun w : NoiseConfig n (j+1) => fun i : NoiseIndex n j => w (.inl i)) :=
      continuous_pi (fun _ => continuous_apply _)
    cases f with
    | inl k => exact (ih V k).comp hold
    | inr l =>
      let R := referenceFamily n V (j+1)
      let U (w : NoiseConfig n (j+1)) := rootedSection (scaleIndex n (j+1)) R (fun i => w (.inr i))
      let P (w : NoiseConfig n (j+1)) := finestField n j (fixedRootMap n j V (fun i => w (.inl i))) l
      have hU : Continuous U := (continuous_rootedSection _ R).comp
        (continuous_pi (fun i => continuous_apply (Sum.inr i)))
      have hV : Continuous P := (continuous_apply l).comp ((continuous_finestField n j).comp
        ((continuous_fixedRootMap n V j).comp hold))
      change Continuous (fun w => relativeKernelCost s (mean (U w) l) (P w))
      exact continuous_relativeCost s ((continuous_mean l).comp hU) hV

theorem continuous_interactingCost (β α : ℝ) (V : Field n) (D : Finset (NoiseIndex n j)) :
    Continuous (interactingCost β α V D) := by
  apply continuous_finsetSum
  intro f _
  cases f with
  | inl p => exact continuous_const.mul (groupFinePlaquetteMark n j V p).continuous
  | inr k => exact continuous_kernelFactor n (α*β) j V k

def interactingCostMap (β α : ℝ) (V : Field n) (D : Finset (NoiseIndex n j))
    (ξ : NoiseConfig n j) : C(D → SU2, ℝ) :=
  ⟨fun u => interactingCost β α V D (Function.updateFinset ξ D u),
    (continuous_interactingCost β α V D).comp (continuous_updateFinset ξ D)⟩

private theorem interactingCost_sub_eq_sum (β α : ℝ) (V : Field n)
    (D A : Finset (NoiseIndex n j)) (w z : NoiseConfig n j) (hagree : ∀ i ∉ A, w i = z i) :
    interactingCost β α V D w - interactingCost β α V D z =
      ∑ f ∈ touching n j D ∩ touching n j A, (factorValue n j β α V f w - factorValue n j β α V f z) := by
  rw [interactingCost, interactingCost, ← sum_sub_distrib]
  symm
  apply sum_subset inter_subset_left
  intro f hf ht
  apply sub_eq_zero.mpr
  apply factorValue_depends
  have ha : f ∉ touching n j A := fun hfA => ht (mem_inter.mpr ⟨hf,hfA⟩)
  exact fun i hi => hagree i (fun hA => Finset.disjoint_left.mp
    (support_disjoint_of_not_touching A f ha) hi hA)

/-- A boundary increment is a local mark of the free field. -/
theorem interactingCostMap_sub_depends (β α : ℝ) (V : Field n)
    (D A : Finset (NoiseIndex n j)) (ξ ζ : NoiseConfig n j) (hagree : ∀ i ∉ A, ξ i = ζ i) :
    DependsOn (fun u => interactingCostMap β α V D ζ u - interactingCostMap β α V D ξ u)
      {i : D | i.val ∈ collar n j A} := by
  intro u v h
  have hz (w : D → SU2) : ∀ i ∉ A,
      Function.updateFinset ζ D w i = Function.updateFinset ξ D w i := by
    intro i hi
    by_cases hD : i ∈ D
    · simp only [Function.updateFinset, dite_eq_left hD]
    · simpa only [Function.updateFinset, dite_eq_right hD] using (hagree i hi).symm
  change interactingCost β α V D (Function.updateFinset ζ D u) -
      interactingCost β α V D (Function.updateFinset ξ D u) =
    interactingCost β α V D (Function.updateFinset ζ D v) -
      interactingCost β α V D (Function.updateFinset ξ D v)
  rw [interactingCost_sub_eq_sum β α V D A _ _ (hz u),
    interactingCost_sub_eq_sum β α V D A _ _ (hz v)]
  apply sum_congr rfl
  intro f hf
  have he (w : NoiseConfig n j) : factorValue n j β α V f (Function.updateFinset w D u) =
      factorValue n j β α V f (Function.updateFinset w D v) := by
    apply factorValue_depends
    intro i hi
    by_cases hD : i ∈ D
    · simpa only [Function.updateFinset, dite_eq_left hD] using
        h ⟨i,hD⟩ (factor_subset_collar n j A f (mem_inter.mp hf).2 hi)
    · simp only [Function.updateFinset, dite_eq_right hD]
  rw [he ζ, he ξ]

/-- With no factor meeting both patches, the four interacting costs
form an additive rectangle. Agreement is required only off the patch
that changes along each edge. -/
theorem interactingCost_rectangle (β α : ℝ) (V : Field n)
    (D A B : Finset (NoiseIndex n j)) (x y z w : NoiseConfig n j)
    (hxy : ∀ i ∉ A, x i = y i) (hzw : ∀ i ∉ A, z i = w i)
    (hxz : ∀ i ∉ B, x i = z i) (hyw : ∀ i ∉ B, y i = w i)
    (hAB : Disjoint (touching n j A) (touching n j B)) :
    interactingCost β α V D w + interactingCost β α V D x =
      interactingCost β α V D y + interactingCost β α V D z := by
  simp only [interactingCost, ← sum_add_distrib]
  apply sum_congr rfl
  intro f _
  by_cases ha : f ∈ touching n j A
  · have hd := support_disjoint_of_not_touching B f (fun hb => Finset.disjoint_left.mp hAB ha hb)
    have he (u v : NoiseConfig n j) (h : ∀ i ∉ B, u i = v i) :
        factorValue n j β α V f u = factorValue n j β α V f v :=
      factorValue_depends n j β α V f u v (fun i hi => h i (fun hB => Finset.disjoint_left.mp hd hi hB))
    rw [← he y w hyw, he x z hxz]
  · have hd := support_disjoint_of_not_touching A f ha
    have he (u v : NoiseConfig n j) (h : ∀ i ∉ A, u i = v i) :
        factorValue n j β α V f u = factorValue n j β α V f v :=
      factorValue_depends n j β α V f u v (fun i hi => h i (fun hA => Finset.disjoint_left.mp hd hi hA))
    rw [← he z w hzw, he x y hxy, add_comm]

theorem fixedCost_eq_interacting_add_exterior (β α : ℝ) (V : Field n)
    (D : Finset (NoiseIndex n j)) (w : NoiseConfig n j) :
    fixedCost n j β α V w =
      interactingCost β α V D w + exteriorCost β α V D w := by
  rw [fixedCost_eq_sum_factorValue, interactingCost, exteriorCost, sum_add_sum_compl]

theorem exteriorCost_update_eq (β α : ℝ) (V : Field n) (D : Finset (NoiseIndex n j))
    (ξ : NoiseConfig n j) (u : D → SU2) :
    exteriorCost β α V D (Function.updateFinset ξ D u) = exteriorCost β α V D ξ := by
  unfold exteriorCost
  apply sum_congr rfl
  intro f hf
  have hd := support_disjoint_of_not_touching D f (mem_compl.mp hf)
  exact factorValue_depends n j β α V f _ _
    (fun i hi => dite_eq_right (fun hD => Finset.disjoint_left.mp hd hi hD))

/-- The same integration weight with the exterior-only factors removed.
The removed factor is retained in the regional partition identity. -/
def interactingWeight (β α : ℝ) (V : Field n) (D : Finset (NoiseIndex n j))
    (ξ : NoiseConfig n j) : C(D → SU2, ℝ) :=
  Real.exp (exteriorCost β α V D ξ) • regionWeight n j β α V D ξ

theorem interactingWeight_apply (β α : ℝ) (V : Field n) (D : Finset (NoiseIndex n j))
    (ξ : NoiseConfig n j) (u : D → SU2) :
    interactingWeight β α V D ξ u =
      Real.exp (-interactingCost β α V D (Function.updateFinset ξ D u)) := by
  change Real.exp (exteriorCost β α V D ξ) *
    Real.exp (-fixedCost n j β α V (Function.updateFinset ξ D u)) = _
  rw [← Real.exp_add, fixedCost_eq_interacting_add_exterior, exteriorCost_update_eq]
  congr 1
  ring

theorem interactingWeight_pos (β α : ℝ) (V : Field n) (D : Finset (NoiseIndex n j))
    (ξ : NoiseConfig n j) (u : D → SU2) :
    0 < interactingWeight β α V D ξ u := by
  rw [interactingWeight_apply]
  exact Real.exp_pos _

theorem interactingWeight_eq_of_collar (β α : ℝ) (V : Field n)
    (D : Finset (NoiseIndex n j)) (ξ ζ : NoiseConfig n j)
    (he : ∀ i ∈ collar n j D, i ∉ D → ξ i = ζ i) :
    interactingWeight β α V D ξ = interactingWeight β α V D ζ := by
  ext u
  rw [interactingWeight_apply, interactingWeight_apply]
  congr 2
  apply sum_congr rfl
  intro f hf
  apply factorValue_depends
  intro i hi
  by_cases hid : i ∈ D
  · simp only [Function.updateFinset, dite_eq_left hid]
  · simpa only [Function.updateFinset, dite_eq_right hid] using
      he i (factor_subset_collar n j D f hf hi) hid

def regionalLogPartition (β α : ℝ) (V : Field n) (D : Finset (NoiseIndex n j))
    (ν : Measure (D → SU2)) (ξ : NoiseConfig n j) : ℝ :=
  logPartition ν (interactingWeight β α V D ξ)

theorem continuous_regionalLogPartition (β α : ℝ) (V : Field n)
    (D : Finset (NoiseIndex n j)) (ν : Measure (D → SU2)) [IsProbabilityMeasure ν] :
    Continuous (regionalLogPartition β α V D ν) := by
  let W (p : NoiseConfig n j × (D → SU2)) :=
    Real.exp (-interactingCost β α V D (Function.updateFinset p.1 D p.2))
  have hupdate : Continuous (fun p : NoiseConfig n j × (D → SU2) => Function.updateFinset p.1 D p.2) := by
    apply continuous_pi
    intro i
    by_cases hi : i ∈ D
    · simpa only [Function.updateFinset, dite_eq_left hi, Function.comp_def] using (continuous_apply ⟨i,hi⟩).comp
        (continuous_snd : Continuous fun p : NoiseConfig n j × (D → SU2) => p.2)
    · simpa only [Function.updateFinset, dite_eq_right hi, Function.comp_def] using (continuous_apply i).comp
        (continuous_fst : Continuous fun p : NoiseConfig n j × (D → SU2) => p.1)
  have hc : Continuous W := ((continuous_interactingCost β α V D).comp hupdate).neg.rexp
  have he : (fun ξ => ∫ u, W (ξ,u) ∂ν) =
      fun ξ => ∫ u, interactingWeight β α V D ξ u ∂ν := by
    funext ξ
    exact integral_congr_ae (ae_of_all _ (fun u => (interactingWeight_apply β α V D ξ u).symm))
  have h := Mettapedia.ProbabilityTheory.ConditionalMoments.continuous_integral_compact ν W hc
  rw [he] at h
  exact h.log (fun ξ => (WilsonBlockElimination.partition_pos ν _
    (interactingWeight_pos β α V D ξ)).ne')

private theorem selectedHaar_probability {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Finset ι)
    {r : ℝ} (hr : 0 < r) (hrπ : r ≤ Real.pi) :
    IsProbabilityMeasure (Measure.pi (fun i : ι => if i ∈ T then smallHaar r else volume)) := by
  let _ := smallHaar_probability hr hrπ
  have (i : ι) : IsProbabilityMeasure (if i ∈ T then smallHaar r else volume) := by
    split_ifs <;> infer_instance
  infer_instance

/-- The exact chart restriction of the original weight. Both the
exterior-only weight and the reference chart mass are explicit. -/
theorem chartPartition_full_eq (β α : ℝ) (V : Field n) (D : Finset (NoiseIndex n j))
    (ξ : NoiseConfig n j) (T : Finset D) {r : ℝ} (hr : 0 < r) (hrπ : r ≤ Real.pi) :
    let ν := Measure.pi (fun i : D => if i ∈ T then smallHaar r else volume)
    chartPartition (regionWeight n j β α V D ξ) T r =
      (volume : Measure (D → SU2)).real (chartEvent T r) *
        Real.exp (-exteriorCost β α V D ξ) *
        Real.exp (regionalLogPartition β α V D ν ξ) := by
  intro ν
  let _ : IsProbabilityMeasure ν := selectedHaar_probability T hr hrπ
  let W := interactingWeight β α V D ξ
  have hZ := WilsonBlockElimination.partition_pos ν W (interactingWeight_pos β α V D ξ)
  rw [chartPartition_eq_cond_product _ _ hrπ]
  change _ * (∫ u, regionWeight n j β α V D ξ u ∂ν) =
    _ * Real.exp (-exteriorCost β α V D ξ) * Real.exp (Real.log (∫ u, W u ∂ν))
  rw [Real.exp_log hZ, mul_assoc, ← integral_const_mul (Real.exp (-exteriorCost β α V D ξ))]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ (fun u => by
    change regionWeight n j β α V D ξ u =
      Real.exp (-exteriorCost β α V D ξ) *
        (Real.exp (exteriorCost β α V D ξ) * regionWeight n j β α V D ξ u)
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul])

section ThermalCost

private theorem kernelFactor_nonneg (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ∀ j (V : Field n) (f : KernelIndex n j) (w : NoiseConfig n j),
      0 ≤ kernelFactor n s j V f w := by
  have hcost {a : ℕ} (U : Field (doubleIndex a))
      (l : StrongCouplingCrossing.Link 4 a) (v : SU2) :
      0 ≤ SU2WilsonAveragedClassical.relativeKernelCost s (mean U l) v :=
    (mul_nonneg hs (sub_nonneg.mpr ((le_abs_self _).trans (abs_pairing_le v _)))).trans
      (relativeKernelCost_ge hs (norm_mean_le U l) v)
  intro j
  induction j with
  | zero =>
    intro V f w
    exact hcost _ _ _
  | succ j ih =>
    intro V f w
    cases f with
    | inl k => exact ih V k (fun i => w (.inl i))
    | inr l => exact hcost _ _ _

private theorem factorValue_nonneg {β α : ℝ} (hβ : 0 ≤ β) (hα : 0 ≤ α)
    (V : Field n) (w : NoiseConfig n j) (f : FactorIndex n j) :
    0 ≤ factorValue n j β α V f w := by
  cases f with
  | inl p =>
    change 0 ≤ β * plaquetteAction p (finestField n j (fixedRootMap n j V w))
    rw [plaquetteAction_apply]
    exact mul_nonneg hβ (potential_bounds _).1
  | inr k => exact kernelFactor_nonneg n (mul_nonneg hα hβ) j V k w

private theorem kernelFactor_reference (n : ℕ) (s : ℝ) :
    ∀ j (V : Field n) (f : KernelIndex n j), kernelFactor n s j V f 1 = 0 := by
  intro j
  induction j with
  | zero =>
    intro V l
    change SU2WilsonAveragedClassical.relativeKernelCost s (mean (rootedSection n V 1) l) (V l) = 0
    rw [rootedSection_one, mean_referenceLift, relativeKernelCost_aligned]
  | succ j ih =>
    intro V f
    cases f with
    | inl k => exact ih V k
    | inr l =>
      change SU2WilsonAveragedClassical.relativeKernelCost s
        (mean (rootedSection (scaleIndex n (j + 1)) (referenceFamily n V (j + 1)) 1) l)
        (finestField n j (fixedRootMap n j V 1) l) = 0
      rw [fixedRootMap_one, ← referenceFamily_eq_finest_one,
        rootedSection_one, mean_referenceLift, relativeKernelCost_aligned]

private theorem interactingCost_reference (β α : ℝ) (V : Field n)
    (D : Finset (NoiseIndex n j)) :
    interactingCost β α V D 1 = β * referenceDebit n j V D := by
  unfold interactingCost referenceDebit touching
  rw [sum_filter, Fintype.sum_sum_type]
  have hzero (k : KernelIndex n j) :
      (if (factorSupport n j (.inr k) ∩ D).Nonempty then
        factorValue n j β α V (.inr k) 1 else 0) = 0 := by
    simp only [factorValue, kernelFactor_reference, ite_self]
  simp_rw [hzero, sum_const_zero, add_zero]
  rw [mul_sum]
  change _ = ∑ p ∈ (univ : Finset (Plaquette 4 (scaleIndex n (j+1)))).filter
      (fun p => ∃ i ∈ D, i ∈ SU2WilsonAveragedRegional.fineSupport n j p),
      β * plaquetteAction p (referenceFamily n V (j+1))
  rw [sum_filter]
  apply sum_congr rfl
  intro p _
  have he : (factorSupport n j (.inl p) ∩ D).Nonempty ↔
      ∃ i ∈ D, i ∈ SU2WilsonAveragedRegional.fineSupport n j p := by
    simp only [factorSupport, Finset.Nonempty, mem_inter, and_comm]
  rw [if_congr he rfl rfl]
  split_ifs
  · change β * plaquetteAction p (finestField n j (fixedRootMap n j V 1)) = _
    rw [fixedRootMap_one, ← referenceFamily_eq_finest_one]
  · rfl

/-- A thermal bound per root controls the actual touching factors of an
identity-masked field, including a local retained-curvature debit. -/
theorem interactingCost_le_of_thermal {β α P uV : ℝ}
    (hβ : 0 < β) (hα : 0 ≤ α) (huV : 0 ≤ uV)
    (V : Field n) (hV : ∀ p : Plaquette 4 n, β * plaquetteAction p V ≤ uV)
    (D : Finset (NoiseIndex n j)) (w : NoiseConfig n j)
    (hout : ∀ i ∉ D, w i = 1) (hP : ∀ i ∈ D, β * potential (w i) ≤ P) :
    interactingCost β α V D w ≤ (D.card : ℝ) * (upperCostFactor α * P + 128 * uV) := by
  have hcost := fixedCost_sub_reference_upper hα hβ.le n j V D w hout
  rw [fixedCost_eq_interacting_add_exterior β α V D w,
    fixedCost_eq_interacting_add_exterior β α V D 1, interactingCost_reference] at hcost
  have houtside : exteriorCost β α V D w = exteriorCost β α V D 1 := by
    have hw : w = Function.updateFinset (1 : NoiseConfig n j) D (fun i => w i.val) := by
      funext i
      by_cases hi : i ∈ D
      · simp only [Function.updateFinset, dite_eq_left hi]
      · simpa only [Function.updateFinset, dite_eq_right hi, Pi.one_apply] using hout i hi
    rw [hw, exteriorCost_update_eq]
  rw [houtside] at hcost
  have hnoise : β * noisePotential n j w ≤ (D.card : ℝ) * P := by
    unfold noisePotential
    rw [← sum_subset (subset_univ D) (fun i _ hi => by
      rw [hout i hi, SU2WilsonAssembly.Periodic.potential_one]), mul_sum]
    exact (sum_le_sum hP).trans_eq (by simp only [sum_const, nsmul_eq_mul])
  have hdeb := mul_le_mul_of_nonneg_left
    (referenceDebit_le n j V D (div_nonneg huV hβ.le) (fun p => (le_div_iff₀ hβ).mpr (by
      simpa only [mul_comm] using hV p))) hβ.le
  have hde : β * (64 * (uV / β) * (D.card : ℝ)) = 64 * uV * (D.card : ℝ) := by
    field_simp
  rw [hde] at hdeb
  have hupper := mul_le_mul_of_nonneg_left hnoise (upperCostFactor_pos hα).le
  nlinarith only [hcost, hdeb, hupper]

/-- The pointwise oscillation between two exteriors charges only the
collar of the changed roots. Both configurations satisfy the stated
thermal bound on that collar, with arbitrary values elsewhere. -/
theorem abs_interactingCost_sub_le {β α P uV : ℝ}
    (hβ : 0 < β) (hα : 0 ≤ α) (hP : 0 ≤ P) (huV : 0 ≤ uV)
    (V : Field n) (hV : ∀ p : Plaquette 4 n, β * plaquetteAction p V ≤ uV)
    (D A : Finset (NoiseIndex n j)) (w z : NoiseConfig n j)
    (hagree : ∀ i ∉ A, w i = z i)
    (hw : ∀ i ∈ collar n j A, β * potential (w i) ≤ P)
    (hz : ∀ i ∈ collar n j A, β * potential (z i) ≤ P) :
    |interactingCost β α V D w - interactingCost β α V D z| ≤
      (2212 * (A.card : ℝ)) * (upperCostFactor α * P + 128 * uV) := by
  let S := collar n j A
  let T := touching n j D ∩ touching n j A
  let Q := (2212 * (A.card : ℝ)) * (upperCostFactor α * P + 128 * uV)
  let f := factorValue n j β α V
  have hb (x : NoiseConfig n j) (hx : ∀ i ∈ S, β * potential (x i) ≤ P) :
      (∑ g ∈ T, f g x) ∈ Set.Icc 0 Q := by
    let X := Function.updateFinset (1 : NoiseConfig n j) S (fun i => x i.val)
    have he : (∑ g ∈ T, f g x) = ∑ g ∈ T, f g X := by
      apply sum_congr rfl
      intro g hg
      exact factorValue_depends n j β α V g _ _ (fun i hi => by
        rw [show X i = x i from dite_eq_left (factor_subset_collar n j A g (mem_inter.mp hg).2 hi)])
    have hT : T ⊆ touching n j S := by
      intro g hg
      obtain ⟨i, hi⟩ := (mem_filter.mp (mem_inter.mp hg).2).2
      exact mem_filter.mpr ⟨mem_univ _, i,
        mem_inter.mpr ⟨(mem_inter.mp hi).1, subset_collar n j A (mem_inter.mp hi).2⟩⟩
    have hcard : (S.card : ℝ) ≤ 2212 * A.card := by exact_mod_cast card_collar_le n j A
    refine ⟨sum_nonneg (fun g _ => factorValue_nonneg hβ.le hα V x g), ?_⟩
    rw [he]
    apply (sum_le_sum_of_subset_of_nonneg hT (fun g _ _ => factorValue_nonneg hβ.le hα V X g)).trans
    exact (interactingCost_le_of_thermal hβ hα huV V hV S X
      (fun i hi => dite_eq_right hi)
      (fun i hi => by simpa only [X, Function.updateFinset, dite_eq_left hi] using hx i hi)).trans
      (mul_le_mul_of_nonneg_right hcard (by positivity [upperCostFactor_pos hα]))
  have he : interactingCost β α V D w - interactingCost β α V D z =
      (∑ g ∈ T, f g w) - ∑ g ∈ T, f g z := by
    rw [interactingCost_sub_eq_sum β α V D A w z hagree, sum_sub_distrib]
  rw [he]
  obtain ⟨hw0, hwq⟩ := hb w hw
  obtain ⟨hz0, hzq⟩ := hb z hz
  exact abs_le.mpr ⟨by linarith only [hw0,hzq], by linarith only [hz0,hwq]⟩

/-- The comparison needs thermal support only in the changed collar.
All free roots outside the collar can have their original reference. -/
theorem abs_regionalLogPartition_sub_le {β α P uV : ℝ}
    (hβ : 0 < β) (hα : 0 ≤ α) (hP : 0 ≤ P) (huV : 0 ≤ uV)
    (V : Field n) (hV : ∀ p : Plaquette 4 n, β * plaquetteAction p V ≤ uV)
    (D A : Finset (NoiseIndex n j)) (ν : Measure (D → SU2)) [IsProbabilityMeasure ν]
    (ξ ζ : NoiseConfig n j) (hagree : ∀ i ∉ A, ξ i = ζ i)
    (hξ : ∀ i ∈ collar n j A, i ∉ D → β * potential (ξ i) ≤ P)
    (hζ : ∀ i ∈ collar n j A, i ∉ D → β * potential (ζ i) ≤ P)
    (hν : ∀ᵐ u ∂ν, ∀ i : D, i.val ∈ collar n j A → β * potential (u i) ≤ P) :
    |regionalLogPartition β α V D ν ξ - regionalLogPartition β α V D ν ζ| ≤
      (2212 * (A.card : ℝ)) * (upperCostFactor α * P + 128 * uV) := by
  let H (w : NoiseConfig n j) (u : D → SU2) :=
    -interactingCost β α V D (Function.updateFinset w D u)
  have hW (w : NoiseConfig n j) : (fun u => Real.exp (H w u)) = interactingWeight β α V D w :=
    funext (fun u => (interactingWeight_apply β α V D w u).symm)
  have hi (w : NoiseConfig n j) : Integrable (fun u => Real.exp (H w u)) ν := by
    rw [hW]
    exact CompactTransferGap.IntegralKernel.integrable_continuous_fun ν (interactingWeight β α V D w).continuous
  have h := abs_log_integral_exp_sub_le ν (H ξ) (H ζ) (hi ξ) (hi ζ) (by
    filter_upwards [hν] with u hu
    simp only [H, neg_sub_neg, abs_sub_comm]
    apply abs_interactingCost_sub_le hβ hα hP huV V hV D A
    · intro i hi
      unfold Function.updateFinset
      split_ifs
      · rfl
      · exact hagree i hi
    · intro i hi
      unfold Function.updateFinset
      split_ifs with hid
      · exact hu ⟨i,hid⟩ hi
      · exact hξ i hi hid
    · intro i hi
      unfold Function.updateFinset
      split_ifs with hid
      · exact hu ⟨i,hid⟩ hi
      · exact hζ i hi hid)
  rw [hW ξ, hW ζ] at h
  exact h

/-- The exact regional partition comparison with arbitrary free roots
outside the selected chart. Its thermal radius cost appears through P. -/
theorem abs_regionalLogPartition_chart_sub_le {β α P uV : ℝ}
    (hβ : 0 < β) (hα : 0 ≤ α) (hP : 0 ≤ P) (huV : 0 ≤ uV)
    (V : Field n) (hV : ∀ p : Plaquette 4 n, β * plaquetteAction p V ≤ uV)
    (D A : Finset (NoiseIndex n j)) (T : Finset D)
    (hT : ∀ i : D, i.val ∈ collar n j A → i ∈ T)
    {r : ℝ} (hr : 0 < r) (hrπ : r ≤ Real.pi) (hscale : β * r^2 / 2 ≤ P)
    (ξ ζ : NoiseConfig n j) (hagree : ∀ i ∉ A, ξ i = ζ i)
    (hξ : ∀ i ∈ collar n j A, i ∉ D → β * potential (ξ i) ≤ P)
    (hζ : ∀ i ∈ collar n j A, i ∉ D → β * potential (ζ i) ≤ P) :
    let ν := Measure.pi (fun i : D => if i ∈ T then smallHaar r else volume)
    |regionalLogPartition β α V D ν ξ - regionalLogPartition β α V D ν ζ| ≤
      (2212 * (A.card : ℝ)) * (upperCostFactor α * P + 128 * uV) := by
  intro ν
  let P₀ (i : D) : Measure SU2 := if i ∈ T then smallHaar r else volume
  let _ := smallHaar_probability hr hrπ
  have (i : D) : IsProbabilityMeasure (P₀ i) := by unfold P₀; split_ifs <;> infer_instance
  apply abs_regionalLogPartition_sub_le hβ hα hP huV V hV D A (Measure.pi P₀) ξ ζ hagree hξ hζ
  apply ae_all_iff.mpr
  intro i
  by_cases hi : i.val ∈ collar n j A
  · have hv : ∀ᵐ v ∂P₀ i, β * potential v ≤ P := by
      change ∀ᵐ v ∂(if i ∈ T then smallHaar r else volume), β * potential v ≤ P
      rw [ite_eq_left (hT i hi)]
      apply _root_.ProbabilityTheory.ae_cond_of_forall_mem (measurableSet_chartBall hrπ)
      intro v hv
      rw [chartBall_eq_potential_lt hr hrπ] at hv
      have hv' : potential v < 1 - Real.cos r := hv
      have hc : 1 - Real.cos r ≤ r^2 / 2 := by
        linarith only [Real.one_sub_sq_div_two_le_cos (x:=r)]
      have hm := mul_le_mul_of_nonneg_left (hv'.le.trans hc) hβ.le
      linarith only [hm,hscale]
    filter_upwards [(measurePreserving_eval P₀ i).quasiMeasurePreserving.ae hv] with u hu _
    exact hu
  · exact ae_of_all _ (fun _ h => (hi h).elim)

/-- The log loss of selecting chart coordinates, with the corresponding
reference chart mass deducted from the partition comparison. -/
theorem regionalLogPartition_chart_loss {α β uV uP : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (huV : 0 ≤ uV) (huP : 0 ≤ uP)
    (V : Field n) (hV : ∀ p : Plaquette 4 n, β * plaquetteAction p V ≤ uV)
    (D : Finset (NoiseIndex n j)) (ξ : NoiseConfig n j)
    (hξ : ∀ i ∈ collar n j D, i ∉ D → β * potential (ξ i) ≤ uP)
    (T : Finset D) {r : ℝ} (hr : 0 < r) (hrπ : r ≤ Real.pi)
    (hsmall : (T.card : ℝ)*chartTail α β j uV uP r < 1) :
    let ν := Measure.pi (fun i : D => if i ∈ T then smallHaar r else volume)
    let δ := (T.card : ℝ)*chartTail α β j uV uP r
    let L := regionalLogPartition β α V D volume ξ - regionalLogPartition β α V D ν ξ -
      Real.log ((volume : Measure (D → SU2)).real (chartEvent T r))
    0 ≤ L ∧ L ≤ δ/(1-δ) := by
  intro ν δ L
  let _ : IsProbabilityMeasure ν := selectedHaar_probability T hr hrπ
  let W := regionWeight n j β α V D ξ
  let M := (volume : Measure (D → SU2)).real (chartEvent T r)
  let E := Real.exp (-exteriorCost β α V D ξ)
  have hM : 0 < M := by
    apply ENNReal.toReal_pos _ (measure_ne_top _ _)
    intro hz
    have hcond := _root_.ProbabilityTheory.cond_eq_zero_of_meas_eq_zero hz
    rw [cond_volume_chartEvent T hrπ] at hcond
    have hu := congrArg (fun μ : Measure (D → SU2) => μ Set.univ) hcond
    change ν Set.univ = (0 : Measure (D → SU2)) Set.univ at hu
    simp at hu
  have hempty : chartEvent (∅ : Finset D) r = Set.univ := by
    ext u
    simp [chartEvent]
  have hfull : chartPartition W ∅ r =
      E * Real.exp (regionalLogPartition β α V D volume ξ) := by
    simpa only [hempty, probReal_univ, one_mul, notMem_empty, ite_false, ← MeasureTheory.volume_pi] using
      chartPartition_full_eq β α V D ξ ∅ hr hrπ
  have hsel : chartPartition W T r =
      M * E * Real.exp (regionalLogPartition β α V D ν ξ) :=
    chartPartition_full_eq β α V D ξ T hr hrπ
  have h := region_chartPartition_log_loss_le n j hα hβ huV huP V hV D ξ hξ hr hrπ T hsmall
  change 0 ≤ Real.log (chartPartition W ∅ r) - Real.log (chartPartition W T r) ∧
    Real.log (chartPartition W ∅ r) - Real.log (chartPartition W T r) ≤ δ/(1-δ) at h
  have hE : 0 < E := Real.exp_pos _
  have he : Real.log (chartPartition W ∅ r) - Real.log (chartPartition W T r) = L := by
    rw [hfull, hsel, Real.log_mul hE.ne' (Real.exp_ne_zero _),
      Real.log_mul (mul_pos hM hE).ne' (Real.exp_ne_zero _), Real.log_mul hM.ne' hE.ne']
    simp only [L, M, Real.log_exp]
    ring
  rwa [he] at h

/-- The true full-Haar partition ratio can use the thermal comparison
on a local chart, plus the actual probability price for that chart.
The chart price is charged on the selected coordinates only. -/
theorem abs_regionalLogPartition_haar_sub_le {α β uV uP P : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (huV : 0 ≤ uV) (huP : 0 ≤ uP) (hP : uP ≤ P)
    (V : Field n) (hV : ∀ p : Plaquette 4 n, β * plaquetteAction p V ≤ uV)
    (D A : Finset (NoiseIndex n j)) (T : Finset D)
    (hT : ∀ i : D, i.val ∈ collar n j A → i ∈ T)
    {r : ℝ} (hr : 0 < r) (hrπ : r ≤ Real.pi) (hscale : β*r^2/2 ≤ P)
    (ξ ζ : NoiseConfig n j) (hagree : ∀ i ∉ A, ξ i = ζ i)
    (hξ : ∀ i ∈ collar n j D, i ∉ D → β * potential (ξ i) ≤ uP)
    (hζ : ∀ i ∈ collar n j D, i ∉ D → β * potential (ζ i) ≤ uP)
    (hsmall : (T.card : ℝ)*chartTail α β j uV uP r < 1) :
    let δ := (T.card : ℝ)*chartTail α β j uV uP r
    |regionalLogPartition β α V D volume ξ - regionalLogPartition β α V D volume ζ| ≤
      (2212 * (A.card : ℝ)) * (upperCostFactor α * P + 128 * uV) + δ/(1-δ) := by
  intro δ
  let ν := Measure.pi (fun i : D => if i ∈ T then smallHaar r else volume)
  let X := collarExterior n j D ξ
  let Z := collarExterior n j D ζ
  have hX : ∀ i ∈ collar n j A, i ∉ D → β * potential (X i) ≤ P := by
    intro i _ _
    unfold X collarExterior
    split_ifs with hi
    · exact (hξ i hi.1 hi.2).trans hP
    · simpa only [SU2WilsonAssembly.Periodic.potential_one, mul_zero] using huP.trans hP
  have hZ : ∀ i ∈ collar n j A, i ∉ D → β * potential (Z i) ≤ P := by
    intro i _ _
    unfold Z collarExterior
    split_ifs with hi
    · exact (hζ i hi.1 hi.2).trans hP
    · simpa only [SU2WilsonAssembly.Periodic.potential_one, mul_zero] using huP.trans hP
  have he (i : NoiseIndex n j) (hi : i ∉ A) : X i = Z i := by
    simp only [X, Z, collarExterior, hagree i hi]
  have hchart := abs_regionalLogPartition_chart_sub_le hβ hα.le (huP.trans hP) huV V hV
    D A T hT hr hrπ hscale X Z he hX hZ
  have hXeq : regionalLogPartition β α V D ν ξ = regionalLogPartition β α V D ν X :=
    congrArg (logPartition ν) (interactingWeight_eq_of_collar β α V D ξ X (collarExterior_agrees n j D ξ))
  have hZeq : regionalLogPartition β α V D ν ζ = regionalLogPartition β α V D ν Z :=
    congrArg (logPartition ν) (interactingWeight_eq_of_collar β α V D ζ Z (collarExterior_agrees n j D ζ))
  dsimp only at hchart
  change |regionalLogPartition β α V D ν X - regionalLogPartition β α V D ν Z| ≤ _ at hchart
  rw [← hXeq, ← hZeq] at hchart
  have h₁ := regionalLogPartition_chart_loss hα hβ huV huP V hV D ξ hξ T hr hrπ hsmall
  have h₂ := regionalLogPartition_chart_loss hα hβ huV huP V hV D ζ hζ T hr hrπ hsmall
  obtain ⟨h₁lo,h₁hi⟩ := h₁
  obtain ⟨h₂lo,h₂hi⟩ := h₂
  exact abs_le.mpr ⟨by linarith only [h₁lo,h₂hi,(abs_le.mp hchart).1],
    by linarith only [h₂lo,h₁hi,(abs_le.mp hchart).2]⟩

end ThermalCost

end Mettapedia.QuantumTheory.YangMills.WilsonCollarPartition
