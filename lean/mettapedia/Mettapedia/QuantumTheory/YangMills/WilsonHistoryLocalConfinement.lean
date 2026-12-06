/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonWindingRegionalPayment
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedThermalResponse

/-!
# Local confinement about curved Wilson reference histories

The fine plaquettes that are flat at the lifted reference include the
primitive interior plaquettes and the physical tiles of the corresponding
plaquettes from the preceding level. Together with the actual soft penalties,
their action controls every independent rooted variable at fixed depth.
Curved plaquettes in the reference are charged only where a root is changed.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section

open Finset MeasureTheory Filter
open scoped Classical Quaternion Topology InnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.WilsonHistoryLocalConfinement

open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge WilsonMaxwellBlock
open SU2WilsonBlockPilot SU2WilsonBlockIntegration SU2WilsonCoordinates
open SU2WilsonAveragedBlock SU2WilsonAveragedClassical SU2WilsonAveragedCurvature
open SU2WilsonAveragedEntropy SU2WilsonAveragedFixedRoot SU2WilsonAveragedLaplace
open SU2WilsonAveragedRegional SU2WilsonAveragedRooted SU2WilsonAveragedRootedHistory
open SU2WilsonAveragedPaths SU2WilsonAveragedKernel SU2WilsonAveragedNormalizer
open SU2WilsonAveragedHessian SU2WilsonAveragedThermalResponse
open SU2WilsonAveragedHaarHistory SU2WilsonAveragedSmallFieldHessian
open SU2WilsonAveragedNormalizerHessian (deriv_deriv_add_of_contDiffAt)
open WilsonWindingRegionalPayment (relativeKernelCost_aligned)
open SU2WilsonAssembly.ScaleTwo (plaquetteAction plaquetteAction_apply totalAction_apply)
open SU2WilsonAssembly.ScaleTwo.FullSource
open WilsonConditionalKinetic

private lemma action_nonneg {n : ℕ} (p : Plaquette 4 n) (U : Field n) :
    0 ≤ plaquetteAction p U := by
  rw [plaquetteAction_apply]
  exact (potential_bounds _).1

private lemma plaquetteAction_le_add_linkPotential {n : ℕ} (U W : Field n)
    (p : Plaquette 4 n) :
    plaquetteAction p U ≤ 2 * plaquetteAction p W +
      8 * ∑ i : Fin 4, potential (U (linkAt p i) * (W (linkAt p i))⁻¹) := by
  let a := holonomy (fun i => U (linkAt p i))
  let b := holonomy (fun i => W (linkAt p i))
  have hp := seminorm_holonomy_sq_le (pairDifference length length_conjugate)
    (fun i => (U (linkAt p i), W (linkAt p i)))
  change length (a * b⁻¹)^2 ≤
    4 * ∑ i : Fin 4, length (U (linkAt p i) * (W (linkAt p i))⁻¹)^2 at hp
  simp only [length_sq_potential, ← mul_sum] at hp
  have ht := potential_mul_le (a * b⁻¹) b
  rw [inv_mul_cancel_right] at ht
  simp only [plaquetteAction_apply]
  change potential a ≤ _
  linarith only [ht, hp]

private lemma sum_plaquetteAction_le_add_linkPotential {n : ℕ} (U W : Field n)
    (T : Finset (Plaquette 4 n)) :
    (∑ p ∈ T, plaquetteAction p U) ≤ 2 * (∑ p ∈ T, plaquetteAction p W) +
      48 * ∑ e : Link 4 n, potential (U e * (W e)⁻¹) := by
  have hp := sum_le_sum (s := T) (fun p _ => plaquetteAction_le_add_linkPotential U W p)
  simp only [sum_add_distrib, ← mul_sum] at hp
  let f (e : Link 4 n) := potential (U e * (W e)⁻¹)
  have ht := sum_le_sum_of_subset_of_nonneg (s := T) (t := univ) (subset_univ _)
    (f := fun p => ∑ i : Fin 4, f (linkAt p i))
    (fun _ _ _ => sum_nonneg (fun _ _ => (potential_bounds _).1))
  rw [sum_linkAt_total f] at ht
  dsimp only [f] at ht
  linarith only [hp, ht]

/-- The actual ordered block and the interior plaquettes pay the curvature
on a selected set of parent plaquettes. -/
theorem parent_curvature_le {n : ℕ} (V : Field n) (U : Field (doubleIndex n))
    (T : Finset (Plaquette 4 n)) :
    (∑ p ∈ T, plaquetteAction p V) ≤
      8 * (∑ q ∈ plaquetteTileSet T, plaquetteAction q U) +
        147456 * interiorAction U + 96 * softPenalty V U := by
  have hp := sum_plaquetteAction_le_add_linkPotential V (blockField U) T
  simp_rw [potential_pair_symm (V _) (blockField U _)] at hp
  have hb := sum_plaquetteAction_blockField_le n T U
  have hi := sum_coarsePotential_interior_le U V
  linarith only [hp, hb, hi]

private def interiorPlaquettes (n : ℕ) : Finset (Plaquette 4 (doubleIndex n)) :=
  univ.filter IsInterior

private lemma sum_interiorPlaquettes {n : ℕ} (U : Field (doubleIndex n)) :
    (∑ p ∈ interiorPlaquettes n, plaquetteAction p U) = interiorAction U := by
  simp only [interiorPlaquettes, interiorAction, sum_filter, plaquetteAction_apply]

/-- Fine plaquettes used to control the fluctuations in the rooted history. -/
def fluctuationPlaquettes (n : ℕ) : (j : ℕ) → Finset (Plaquette 4 (scaleIndex n (j + 1)))
  | 0 => interiorPlaquettes n
  | j + 1 => interiorPlaquettes (scaleIndex n (j + 1)) ∪
      plaquetteTileSet (fluctuationPlaquettes n j)

lemma interior_subset_fluctuationPlaquettes (n : ℕ) (j : ℕ) :
    interiorPlaquettes (scaleIndex n j) ⊆ fluctuationPlaquettes n j := by
  cases j with
  | zero => exact Subset.refl _
  | succ j => exact subset_union_left

private lemma tile_parent {n : ℕ} (p : Plaquette 4 n) (i : Fin 2 × Fin 2) :
    (lowerSite (blockPlaquetteTile p i).1, (blockPlaquetteTile p i).2) = p := by
  apply Prod.ext
  · rw [blockPlaquetteTile_eq_embed, embed_corner_lowerSite]
  · rfl

/-- The lifted reference has identity holonomy on every selected
fluctuation plaquette, including at periodic seams. -/
theorem fluctuationPlaquettes_reference_flat (n : ℕ) (V : Field n) :
    ∀ j (p : Plaquette 4 (scaleIndex n (j + 1))), p ∈ fluctuationPlaquettes n j →
      holonomy (fun i => referenceFamily n V (j + 1) (linkAt p i)) = 1 := by
  intro j
  induction j with
  | zero =>
    intro p hp
    exact interior_reference_flat V p ((mem_filter.mp hp).2)
  | succ j ih =>
    intro p hp
    change p ∈ interiorPlaquettes (scaleIndex n (j + 1)) ∪
      plaquetteTileSet (fluctuationPlaquettes n j) at hp
    change holonomy (fun i => referenceLift (referenceFamily n V (j + 1)) (linkAt p i)) = 1
    rcases mem_union.mp hp with hp | hp
    · exact interior_reference_flat _ p ((mem_filter.mp hp).2)
    · obtain ⟨⟨q, t⟩, hqt, rfl⟩ := mem_image.mp hp
      have hq : q ∈ fluctuationPlaquettes n j := (mem_product.mp hqt).1
      rw [holonomy_referenceLift]
      split_ifs
      · simpa only [tile_parent] using ih q hq
      · rfl

/-- The positive classical cost supported on the reference-flat finest
plaquettes and on the complete history of kernel penalties. -/
def fluctuationAction (n j : ℕ) (α : ℝ) (V : Field n) (u : NoiseConfig n j) : ℝ :=
  (∑ p ∈ fluctuationPlaquettes n j, plaquetteAction p
    (finestField n j (fixedRootMap n j V u))) +
    α * historyPenalty n j (V, fixedRootMap n j V u)

private lemma fluctuationAction_nonneg {α : ℝ} (hα : 0 ≤ α)
    (n j : ℕ) (V : Field n) (u : NoiseConfig n j) :
    0 ≤ fluctuationAction n j α V u :=
  add_nonneg (sum_nonneg (fun _ _ => action_nonneg _ _))
    (mul_nonneg hα (historyPenalty_nonneg n j _))

def parentCurvatureFactor (α : ℝ) : ℝ := 147464 + 96 / α

def confinementFactor (α : ℝ) : ℕ → ℝ
  | 0 => 2 * (65536 + 32 / α)
  | j + 1 => 2 * (65536 + 32 / α) + 17 * parentCurvatureFactor α * confinementFactor α j

lemma confinementFactor_pos {α : ℝ} (hα : 0 < α) (j : ℕ) : 0 < confinementFactor α j := by
  induction j with
  | zero => unfold confinementFactor; positivity
  | succ j ih => unfold confinementFactor parentCurvatureFactor; positivity

lemma confinementFactor_one_le {α : ℝ} (hα : 0 < α) (j : ℕ) : 1 ≤ confinementFactor α j := by
  have hbase : 1 ≤ 2 * (65536 + 32 / α) := by
    linarith only [div_nonneg (by norm_num : 0 ≤ (32 : ℝ)) hα.le]
  cases j with
  | zero => exact hbase
  | succ j =>
    rw [confinementFactor]
    have hparent : 0 ≤ parentCurvatureFactor α := by unfold parentCurvatureFactor; positivity
    exact hbase.trans (le_add_of_nonneg_right (by positivity [confinementFactor_pos hα j]))

/-- Every root is controlled before volume and all coarse and fine fields.
The coefficient records the depth of the exact history. -/
theorem noise_le_fluctuationAction {α : ℝ} (hα : 0 < α) (n : ℕ) :
    ∀ j (V : Field n) (u : NoiseConfig n j),
      noisePotential n j u ≤ confinementFactor α j * fluctuationAction n j α V u := by
  intro j
  induction j with
  | zero =>
    intro V u
    have h := rootedDistance_le_positiveAction hα V (rootedSection n V u)
    rw [rootedDistance_rootedSection] at h
    have h0 := positiveAction_nonneg hα.le V (rootedSection n V u)
    change noisePotential n 0 u ≤ (65536 + 32 / α) * positiveAction α V (rootedSection n V u) at h
    change noisePotential n 0 u ≤ confinementFactor α 0 *
      ((∑ p ∈ interiorPlaquettes n, plaquetteAction p (rootedSection n V u)) +
        α * softPenalty V (rootedSection n V u))
    rw [sum_interiorPlaquettes]
    change noisePotential n 0 u ≤ 2 * (65536 + 32 / α) * positiveAction α V (rootedSection n V u)
    linarith only [h, mul_nonneg (by positivity : 0 ≤ 65536 + 32 / α) h0]
  | succ j ih =>
    intro V u
    let v : NoiseConfig n j := fun i => u (.inl i)
    let w : RootConfig (scaleIndex n (j + 1)) := fun i => u (.inr i)
    let P := finestField n j (fixedRootMap n j V v)
    let R := referenceFamily n V (j + 1)
    let U := rootedSection (scaleIndex n (j + 1)) R w
    let E := ∑ p ∈ fluctuationPlaquettes n (j + 1), plaquetteAction p U
    let K := softPenalty P U
    let Pold := historyPenalty n j (V, fixedRootMap n j V v)
    have hE : 0 ≤ E := sum_nonneg (fun _ _ => action_nonneg _ _)
    have hK : 0 ≤ K := softPenalty_nonneg _ _
    have hPold : 0 ≤ Pold := historyPenalty_nonneg n j _
    have hI : interiorAction U ≤ E := by
      rw [← sum_interiorPlaquettes]
      exact sum_le_sum_of_subset_of_nonneg (interior_subset_fluctuationPlaquettes n (j + 1))
        (fun _ _ _ => action_nonneg _ _)
    have hT : (∑ p ∈ plaquetteTileSet (fluctuationPlaquettes n j), plaquetteAction p U) ≤ E :=
      sum_le_sum_of_subset_of_nonneg (show _ ⊆ fluctuationPlaquettes n (j + 1) from subset_union_right)
        (fun _ _ _ => action_nonneg _ _)
    have hA : fluctuationAction n (j + 1) α V u = E + α * (K + Pold) := rfl
    have hAold : fluctuationAction n j α V v =
        (∑ p ∈ fluctuationPlaquettes n j, plaquetteAction p P) + α * Pold := rfl
    have hpar := parent_curvature_le P U (fluctuationPlaquettes n j)
    have hAstep : fluctuationAction n j α V v ≤
        parentCurvatureFactor α * fluctuationAction n (j + 1) α V u := by
      rw [hA, hAold]
      unfold parentCurvatureFactor
      have hEq : (147464 + 96 / α) * (E + α * (K + Pold)) =
          147464 * E + 96 * K + α * Pold +
            96 / α * E + 147464 * α * K + (147463 * α + 96) * Pold := by
        field_simp
        ring
      rw [hEq]
      linarith only [hpar, hT, hI,
        mul_nonneg (by positivity : 0 ≤ 96 / α) hE,
        mul_nonneg (by positivity : 0 ≤ 147464 * α) hK,
        mul_nonneg (by positivity : 0 ≤ 147463 * α + 96) hPold]
    have hD := rootedDistance_triangle_reference P R U
    rw [show rootedDistance R U = ∑ i : RootIndex (scaleIndex n (j + 1)), potential (w i)
      from rootedDistance_rootedSection _ _ _] at hD
    have hN := fixed_finest_distance_le_noise n j V v
    change (∑ e : Link 4 (scaleIndex n (j + 1)), potential (P e * (R e)⁻¹)) ≤
      noisePotential n j v at hN
    have hG := rootedDistance_le_positiveAction hα P U
    change rootedDistance P U ≤ (65536 + 32 / α) * (interiorAction U + α * K) at hG
    have hf : interiorAction U + α * K ≤ fluctuationAction n (j + 1) α V u := by
      rw [hA]
      linarith only [hI, mul_nonneg hα.le hPold]
    have hG' := hG.trans (mul_le_mul_of_nonneg_left hf (by positivity))
    have hOld := (ih V v).trans (mul_le_mul_of_nonneg_left hAstep (confinementFactor_pos hα j).le)
    rw [noisePotential_succ, confinementFactor]
    change noisePotential n j v + (∑ i, potential (w i)) ≤ _
    linarith only [hN, hD, hG', hOld]

private lemma finestField_fixed_one (n j : ℕ) (V : Field n) :
    finestField n j (fixedRootMap n j V 1) = referenceFamily n V (j + 1) := by
  rw [fixedRootMap_one, referenceFamily_eq_finest_one]

private lemma kernelFactor_one (n : ℕ) (s : ℝ) :
    ∀ j (V : Field n) (k : KernelIndex n j), kernelFactor n s j V k 1 = 0 := by
  intro j
  induction j with
  | zero =>
    intro V l
    change relativeKernelCost s (mean (rootedSection n V 1) l) (V l) = 0
    rw [rootedSection_one, mean_referenceLift, relativeKernelCost_aligned]
  | succ j ih =>
    intro V k
    cases k with
    | inl k => exact ih V k
    | inr l =>
      change relativeKernelCost s
        (mean (rootedSection (scaleIndex n (j + 1)) (referenceFamily n V (j + 1)) 1) l)
        (finestField n j (fixedRootMap n j V 1) l) = 0
      rw [finestField_fixed_one, rootedSection_one, mean_referenceLift, relativeKernelCost_aligned]

private lemma fixedCost_one (n j : ℕ) (β α : ℝ) (V : Field n) :
    fixedCost n j β α V 1 =
      β * SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j + 1))
        (referenceFamily n V (j + 1)) := by
  rw [fixedCost_eq_factors, finestField_fixed_one]
  simp only [kernelFactor_one, sum_const_zero, add_zero]

private def touchedPlaquettes (n j : ℕ) (S : Finset (NoiseIndex n j)) :
    Finset (Plaquette 4 (scaleIndex n (j + 1))) :=
  univ.filter (fun p => ∃ i ∈ S, i ∈ fineSupport n j p)

/-- The part of the retained plaquette baseline incident to the changed
root set. The background outside this set cancels in cost increments. -/
def referenceDebit (n j : ℕ) (V : Field n) (S : Finset (NoiseIndex n j)) : ℝ :=
  ∑ p ∈ touchedPlaquettes n j S, plaquetteAction p (referenceFamily n V (j + 1))

private lemma card_touchedPlaquettes_le (n j : ℕ) (S : Finset (NoiseIndex n j)) :
    (touchedPlaquettes n j S).card ≤ 64 * S.card := by
  have hsub : touchedPlaquettes n j S ⊆
      S.biUnion (fun i => univ.filter (fun p => i ∈ fineSupport n j p)) := by
    intro p hp
    obtain ⟨i, hi, hip⟩ := (mem_filter.mp hp).2
    exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _, hip⟩⟩
  exact (card_le_card hsub).trans (by
    simpa only [Nat.mul_comm] using card_biUnion_le_card_mul S _ 64
      (fun i _ => fine_incidence_le n j i))

/-- The retained plaquette whose action bounds an inherited face. -/
def retainedPlaquette (n : ℕ) : (j : ℕ) → Plaquette 4 (scaleIndex n j) → Plaquette 4 n
  | 0, p => p
  | j+1, p => retainedPlaquette n j (lowerSite p.1, p.2)

theorem referenceFamily_action_le_retainedPlaquette (n : ℕ) (V : Field n) :
    ∀ j (p : Plaquette 4 (scaleIndex n j)),
      plaquetteAction p (referenceFamily n V j) ≤ plaquetteAction (retainedPlaquette n j p) V := by
  intro j
  induction j with
  | zero => intro p; exact le_rfl
  | succ j ih =>
    intro p
    change plaquetteAction p (referenceLift (referenceFamily n V j)) ≤
      plaquetteAction (retainedPlaquette n j (lowerSite p.1, p.2)) V
    exact (SU2WilsonAssembly.ScaleTwo.TreeGauge.plaquetteAction_referenceLift_le _ _ p).trans (ih _)

/-- Pay the reference debit using only retained ancestors of touched
plaquettes. The coefficient is independent of volume and depth. -/
theorem referenceDebit_le_of_retained (n j : ℕ) (V : Field n) (S : Finset (NoiseIndex n j))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hV : ∀ p : Plaquette 4 (scaleIndex n (j+1)), (∃ i ∈ S, i ∈ fineSupport n j p) →
      plaquetteAction (retainedPlaquette n (j+1) p) V ≤ ε) :
    referenceDebit n j V S ≤ 64 * ε * S.card := by
  have h := sum_le_sum (s := touchedPlaquettes n j S)
    (fun p hp => (referenceFamily_action_le_retainedPlaquette n V (j+1) p).trans
      (hV p (mem_filter.mp hp).2))
  simp only [sum_const, nsmul_eq_mul] at h
  have hcard : ((touchedPlaquettes n j S).card : ℝ) ≤ 64 * S.card := by
    exact_mod_cast card_touchedPlaquettes_le n j S
  unfold referenceDebit
  nlinarith only [h, mul_le_mul_of_nonneg_right hcard hε]

/-- A global retained curvature bound is sufficient for the reference debit. -/
theorem referenceDebit_le (n j : ℕ) (V : Field n) (S : Finset (NoiseIndex n j))
    {ε : ℝ} (hε : 0 ≤ ε) (hV : ∀ p, plaquetteAction p V ≤ ε) :
    referenceDebit n j V S ≤ 64 * ε * S.card :=
  referenceDebit_le_of_retained n j V S hε (fun _ _ => hV _)

private lemma untouched_action_eq (n j : ℕ) (V : Field n) (S : Finset (NoiseIndex n j))
    (u : NoiseConfig n j) (hu : ∀ i ∉ S, u i = 1)
    (p : Plaquette 4 (scaleIndex n (j + 1))) (hp : p ∉ touchedPlaquettes n j S) :
    plaquetteAction p (finestField n j (fixedRootMap n j V u)) =
      plaquetteAction p (referenceFamily n V (j + 1)) := by
  have he := finePlaquette_depends n j V p u 1 (fun i hi =>
    hu i (fun hS => hp (mem_filter.mpr ⟨mem_univ _, i, hS, hi⟩)))
  change plaquetteAction p (finestField n j (fixedRootMap n j V u)) =
    plaquetteAction p (finestField n j (fixedRootMap n j V 1)) at he
  rw [finestField_fixed_one] at he
  exact he

private lemma reference_action_difference (n j : ℕ) (V : Field n) (S : Finset (NoiseIndex n j))
    (u : NoiseConfig n j) (hu : ∀ i ∉ S, u i = 1) :
    SU2WilsonAssembly.ScaleTwo.totalAction _ (finestField n j (fixedRootMap n j V u)) -
      SU2WilsonAssembly.ScaleTwo.totalAction _ (referenceFamily n V (j + 1)) =
        (∑ p ∈ touchedPlaquettes n j S, plaquetteAction p
          (finestField n j (fixedRootMap n j V u))) - referenceDebit n j V S := by
  unfold referenceDebit
  simp only [totalAction_apply, ← sum_sub_distrib]
  simpa only [plaquetteAction_apply] using
    (sum_subset (subset_univ _) (fun p _ hp => sub_eq_zero.mpr
      (untouched_action_eq n j V S u hu p hp))).symm

private lemma fluctuationAction_le_touched (n j : ℕ) (α : ℝ) (V : Field n)
    (S : Finset (NoiseIndex n j)) (u : NoiseConfig n j) (hu : ∀ i ∉ S, u i = 1) :
    fluctuationAction n j α V u ≤
      (∑ p ∈ touchedPlaquettes n j S, plaquetteAction p (finestField n j (fixedRootMap n j V u))) +
        α * historyPenalty n j (V, fixedRootMap n j V u) := by
  unfold fluctuationAction
  apply add_le_add_left
  let U := finestField n j (fixedRootMap n j V u)
  let P := fluctuationPlaquettes n j
  let T := touchedPlaquettes n j S
  change (∑ p ∈ P, plaquetteAction p U) ≤ ∑ p ∈ T, plaquetteAction p U
  have he : (∑ p ∈ P ∩ T, plaquetteAction p U) = ∑ p ∈ P, plaquetteAction p U :=
    sum_subset inter_subset_left (fun p hP hPT => by
      have hT : p ∉ T := fun hT => hPT (mem_inter.mpr ⟨hP, hT⟩)
      rw [untouched_action_eq n j V S u hu p hT, plaquetteAction_apply,
        fluctuationPlaquettes_reference_flat n V j p hP, SU2WilsonAssembly.Periodic.potential_one])
  rw [← he]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun p _ _ => action_nonneg p U)

/-- Local relative cost of all noise in a changed set, under the exact
normalized-kernel history. The curvature debit is supported on that set's
incident plaquettes, including when the retained field is curved. -/
theorem fixedCost_sub_reference_lower {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (n j : ℕ) (V : Field n) (S : Finset (NoiseIndex n j))
    (u : NoiseConfig n j) (hu : ∀ i ∉ S, u i = 1) :
    β * (confinementFactor α j)⁻¹ * noisePotential n j u - β * referenceDebit n j V S ≤
      fixedCost n j β α V u - fixedCost n j β α V 1 := by
  have hF := confinementFactor_pos hα j
  have hM : noisePotential n j u / confinementFactor α j ≤ fluctuationAction n j α V u :=
    (div_le_iff₀ hF).mpr (by
      simpa only [mul_comm] using noise_le_fluctuationAction hα n j V u)
  have hM' := mul_le_mul_of_nonneg_left (hM.trans (fluctuationAction_le_touched n j α V S u hu)) hβ
  have hh := (historyCost_bounds n hβ hα.le j V (fixedRootMap n j V u)).1
  change β * (SU2WilsonAssembly.ScaleTwo.totalAction _ (finestField n j (fixedRootMap n j V u)) +
    α * historyPenalty n j (V, fixedRootMap n j V u)) ≤ fixedCost n j β α V u at hh
  rw [fixedCost_one]
  have he := congrArg (β * ·) (reference_action_difference n j V S u hu)
  simp only [mul_sub] at he
  rw [show β * (confinementFactor α j)⁻¹ * noisePotential n j u =
    β * (noisePotential n j u / confinementFactor α j) from by ring]
  linarith only [hM', hh, he]

private lemma relativeKernelCost_le_meanGap {s : ℝ} (hs : 0 ≤ s) {q : ℍ}
    (hq : ‖q‖ ≤ 1) (v : SU2) :
    relativeKernelCost s q v ≤ s * (1 - pairing v q) := by
  let f (r : ℝ) := Real.log (radialZ s r)
  have hd (r : ℝ) : HasDerivAt f (s * radialMean s r) r := hasDerivAt_log_radialZ s r
  have hm : MonotoneOn f (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (continuous_iff_continuousAt.mpr (fun r => (hd r).continuousAt)).continuousOn
    · exact fun r _ => (hd r).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [(hd r).deriv]
      exact mul_nonneg hs (radialMean_nonneg hs (interior_subset hr).1)
  have hz := hm ⟨norm_nonneg q, hq⟩ (by simp) hq
  rw [relativeKernelCost_eq]
  dsimp only [f] at hz
  unfold radialRemainder
  linarith only [hz]

private lemma sum_kernelCost_le_reference {n : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (P R : Field n) (U : Field (doubleIndex n)) :
    (∑ l : Link 4 n, relativeKernelCost s (mean U l) (P l)) ≤
      s * (rootedDistance R U / 2 + 2 * ∑ l : Link 4 n, potential (P l * (R l)⁻¹)) := by
  let f (e : Link 4 (doubleIndex n)) := potential (gaugeFix U e * (referenceLift R e)⁻¹)
  let m (l : Link 4 n) := potential (P l * (R l)⁻¹)
  have hrow (l : Link 4 n) (b : MaxwellAveragedBlock.Cell 4) :
      potential (path U l b * (P l)⁻¹) ≤
        4 * (f (MaxwellAveragedBlock.cellPoint l.1 b, l.2) +
          f (MaxwellAveragedBlock.cellPoint l.1 b + step l.2, l.2)) + 2 * m l := by
    have h := potential_mul_le (path U l b * (R l)⁻¹) (R l * (P l)⁻¹)
    rw [show path U l b * (R l)⁻¹ * (R l * (P l)⁻¹) = path U l b * (P l)⁻¹ by group,
      potential_pair_symm (R l) (P l)] at h
    have hp : potential (path U l b * (R l)⁻¹) ≤
        2 * (f (MaxwellAveragedBlock.cellPoint l.1 b, l.2) +
          f (MaxwellAveragedBlock.cellPoint l.1 b + step l.2, l.2)) := by
      rw [path_eq_gaugeFix_pair, ← referenceLift_pair R l.1 b l.2]
      exact potential_product_pair_le _ _ _ _
    linarith only [h, hp]
  have hmean (l : Link 4 n) : 1 - pairing (P l) (mean U l) =
      (1/16 : ℝ) * ∑ b : MaxwellAveragedBlock.Cell 4, potential (path U l b * (P l)⁻¹) := by
    have he : pairing (P l) (mean U l) =
        (1/16 : ℝ) * ∑ b : MaxwellAveragedBlock.Cell 4, (1 - potential (path U l b * (P l)⁻¹)) := by
      simp only [mean, pairing, inner_smul_right, inner_sum]
      change (1/16 : ℝ) * (∑ b : MaxwellAveragedBlock.Cell 4,
        pairing (P l) (quaternion (path U l b))) = _
      simp only [pairing_quaternion]
    rw [he]
    simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  have hsum := sum_le_sum (fun l (_ : l ∈ (univ : Finset (Link 4 n))) =>
    sum_le_sum (fun b (_ : b ∈ (univ : Finset (MaxwellAveragedBlock.Cell 4))) => hrow l b))
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hsum
  have hpair := sum_cells_pair n f
  simp only [sum_add_distrib] at hpair
  rw [hpair] at hsum
  change _ ≤ 4 * (2 * rootedDistance R U) +
    2 * ((2 : ℝ)^4 * ∑ l : Link 4 n, potential (P l * (R l)⁻¹)) at hsum
  norm_num only [show (2 : ℝ)^4 = 16 by norm_num] at hsum
  have hk := sum_le_sum (fun l (_ : l ∈ (univ : Finset (Link 4 n))) =>
    relativeKernelCost_le_meanGap hs (norm_mean_le U l) (P l))
  simp_rw [hmean, ← mul_sum] at hk
  have hg := mul_le_mul_of_nonneg_left hsum hs
  nlinarith only [hk, hg]

private lemma kernelFactor_sum_le_noise {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    ∀ j (V : Field n) (u : NoiseConfig n j),
      (∑ k : KernelIndex n j, kernelFactor n s j V k u) +
        2 * s * (∑ e : Link 4 (scaleIndex n (j + 1)), potential
          (finestField n j (fixedRootMap n j V u) e * (referenceFamily n V (j + 1) e)⁻¹)) ≤
        (5/2 : ℝ) * s * noisePotential n j u := by
  intro j
  induction j with
  | zero =>
    intro V u
    have h := sum_kernelCost_le_reference hs V V (rootedSection n V u)
    rw [rootedDistance_rootedSection] at h
    simp only [mul_inv_cancel, SU2WilsonAssembly.Periodic.potential_one, sum_const_zero, mul_zero,
      add_zero] at h
    change (∑ l : Link 4 n, relativeKernelCost s (mean (rootedSection n V u) l) (V l)) +
        2 * s * (∑ e : Link 4 (doubleIndex n), potential
          (rootedSection n V u e * (referenceLift V e)⁻¹)) ≤
        (5/2 : ℝ) * s * (∑ i : RootIndex n, potential (u i))
    rw [fullDistance_rootedSection]
    linarith only [h]
  | succ j ih =>
    intro V u
    let v : NoiseConfig n j := fun i => u (.inl i)
    let w : RootConfig (scaleIndex n (j + 1)) := fun i => u (.inr i)
    let P := finestField n j (fixedRootMap n j V v)
    let R := referenceFamily n V (j + 1)
    let U := rootedSection (scaleIndex n (j + 1)) R w
    have h := sum_kernelCost_le_reference hs P R U
    rw [show rootedDistance R U = ∑ i, potential (w i) from rootedDistance_rootedSection _ _ _] at h
    have ho := ih V v
    rw [kernelFactor_sum_succ, noisePotential_succ]
    change (∑ k : KernelIndex n j, kernelFactor n s j V k v) +
        (∑ l : Link 4 (scaleIndex n (j + 1)), relativeKernelCost s (mean U l) (P l)) +
        2 * s * (∑ e : Link 4 (doubleIndex (scaleIndex n (j + 1))), potential
          (U e * (referenceLift R e)⁻¹)) ≤
        (5/2 : ℝ) * s * (noisePotential n j v + ∑ i, potential (w i))
    rw [show (∑ e : Link 4 (doubleIndex (scaleIndex n (j + 1))), potential
      (U e * (referenceLift R e)⁻¹)) = ∑ i, potential (w i) from fullDistance_rootedSection _ _ _]
    change (∑ k : KernelIndex n j, kernelFactor n s j V k v) +
        2 * s * (∑ e : Link 4 (scaleIndex n (j + 1)), potential (P e * (R e)⁻¹)) ≤ _ at ho
    linarith only [ho, h]

def upperCostFactor (α : ℝ) : ℝ := 48 + (5/2 : ℝ) * α

lemma upperCostFactor_pos {α : ℝ} (hα : 0 ≤ α) : 0 < upperCostFactor α := by
  unfold upperCostFactor
  positivity

/-- The same local debit controls the upper relative cost without dropping
any kernel normalizer. -/
theorem fixedCost_sub_reference_upper {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (n j : ℕ) (V : Field n) (S : Finset (NoiseIndex n j))
    (u : NoiseConfig n j) (hu : ∀ i ∉ S, u i = 1) :
    fixedCost n j β α V u - fixedCost n j β α V 1 ≤
      β * upperCostFactor α * noisePotential n j u + β * referenceDebit n j V S := by
  let U := finestField n j (fixedRootMap n j V u)
  let R := referenceFamily n V (j + 1)
  have hS := sum_plaquetteAction_le_add_linkPotential U R (touchedPlaquettes n j S)
  have hM : (∑ e, potential (U e * (R e)⁻¹)) ≤ noisePotential n j u :=
    fixed_finest_distance_le_noise n j V u
  change (∑ p ∈ touchedPlaquettes n j S, plaquetteAction p U) ≤
    2 * referenceDebit n j V S + 48 * (∑ e, potential (U e * (R e)⁻¹)) at hS
  have hh := mul_le_mul_of_nonneg_left hS hβ
  have hm := mul_le_mul_of_nonneg_left hM hβ
  have hk := kernelFactor_sum_le_noise (mul_nonneg hα hβ) n j V u
  have hn : 0 ≤ 2 * (α*β) * (∑ e, potential (U e * (R e)⁻¹)) :=
    mul_nonneg (by positivity) (sum_nonneg (fun _ _ => (potential_bounds _).1))
  change (∑ k : KernelIndex n j, kernelFactor n (α*β) j V k u) +
    2 * (α*β) * (∑ e, potential (U e * (R e)⁻¹)) ≤ _ at hk
  rw [fixedCost_one, fixedCost_eq_factors]
  unfold upperCostFactor
  have he := congrArg (β * ·) (reference_action_difference n j V S u hu)
  simp only [mul_sub] at he
  change β * SU2WilsonAssembly.ScaleTwo.totalAction _ U -
    β * SU2WilsonAssembly.ScaleTwo.totalAction _ R = _ at he
  change β * SU2WilsonAssembly.ScaleTwo.totalAction _ U +
    (∑ k : KernelIndex n j, kernelFactor n (α*β) j V k u) -
      β * SU2WilsonAssembly.ScaleTwo.totalAction _ R ≤ _
  linarith only [hh, hm, hn, hk, he]

/-- The exact normalized history factors in the reference-flat part of
the action. The other finest Wilson faces retain their original costs. -/
def fluctuationFactor (n j : ℕ) (β α : ℝ) (V : Field n) :
    FactorIndex n j → NoiseConfig n j → ℝ
  | .inl p, u =>
    if p ∈ fluctuationPlaquettes n j then factorValue n j β α V (.inl p) u else 0
  | .inr k, u => kernelFactor n (α*β) j V k u

theorem fluctuationFactor_depends (n j : ℕ) (β α : ℝ) (V : Field n)
    (f : FactorIndex n j) :
    WilsonLocalResponse.DependsOn (factorSupport n j f) (fluctuationFactor n j β α V f) := by
  cases f with
  | inl p =>
    intro u v h
    by_cases hp : p ∈ fluctuationPlaquettes n j
    · simpa only [fluctuationFactor, ite_eq_left hp] using
        factorValue_depends n j β α V (.inl p) u v h
    · simp [fluctuationFactor, hp]
  | inr k => exact kernelFactor_depends n (α*β) j V k

private theorem kernelFactor_nonneg {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    ∀ j (V : Field n) (k : KernelIndex n j) (u : NoiseConfig n j),
      0 ≤ kernelFactor n s j V k u := by
  have h {m : ℕ} (W : Field m) (U : Field (doubleIndex m)) (l : Link 4 m) :
      0 ≤ relativeKernelCost s (mean U l) (W l) :=
    (mul_nonneg hs (softGap_nonneg W U l)).trans
      (relativeKernelCost_ge hs (norm_mean_le U l) (W l))
  intro j
  induction j with
  | zero => intro V l u; exact h V (rootedSection n V u) l
  | succ j ih =>
    intro V k u
    cases k with
    | inl k => exact ih V k _
    | inr l => exact h _ _ l

theorem fluctuationFactor_nonneg {β α : ℝ} (hβ : 0 ≤ β) (hα : 0 ≤ α)
    (n j : ℕ) (V : Field n) (f : FactorIndex n j) (u : NoiseConfig n j) :
    0 ≤ fluctuationFactor n j β α V f u := by
  cases f with
  | inl p =>
    simp only [fluctuationFactor]
    split_ifs
    · simpa only [factorValue, SU2WilsonAveragedSmallFieldVariance.groupFinePlaquetteMark,
        ContinuousMap.comp_apply, ContinuousMap.coe_mk] using mul_nonneg hβ (action_nonneg p
          (finestField n j (fixedRootMap n j V u)))
    · exact le_rfl
  | inr k => exact kernelFactor_nonneg (mul_nonneg hα hβ) n j V k u

private theorem sum_fluctuationFactor_eq (n j : ℕ) (β α : ℝ) (V : Field n)
    (u : NoiseConfig n j) :
    ∑ f : FactorIndex n j, fluctuationFactor n j β α V f u =
      β * (∑ p ∈ fluctuationPlaquettes n j,
        plaquetteAction p (finestField n j (fixedRootMap n j V u))) +
          ∑ k : KernelIndex n j, kernelFactor n (α*β) j V k u := by
  rw [Fintype.sum_sum_type]
  simp only [fluctuationFactor, factorValue, SU2WilsonAveragedSmallFieldVariance.groupFinePlaquetteMark,
    ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [mul_sum]
  simp only [← sum_filter]
  congr 1
  rw [filter_mem_eq_inter, univ_inter]

theorem fixedCost_eq_fluctuationFactors_add (n j : ℕ) (β α : ℝ) (V : Field n)
    (u : NoiseConfig n j) :
    fixedCost n j β α V u =
      (∑ f : FactorIndex n j, fluctuationFactor n j β α V f u) +
        β * ∑ p ∈ univ \ fluctuationPlaquettes n j,
          plaquetteAction p (finestField n j (fixedRootMap n j V u)) := by
  rw [fixedCost_eq_factors, sum_fluctuationFactor_eq, totalAction_apply]
  let g := fun p : Plaquette 4 (scaleIndex n (j+1)) =>
    potential (holonomy (fun i => finestField n j (fixedRootMap n j V u) (linkAt p i)))
  have h := sum_sdiff (f := g) (subset_univ (fluctuationPlaquettes n j))
  simp only [plaquetteAction_apply]
  change β * (∑ p, g p) + _ = β * (∑ p ∈ fluctuationPlaquettes n j, g p) + _ +
    β * ∑ p ∈ univ \ fluctuationPlaquettes n j, g p
  rw [← h]
  ring

/-- Two-sided bounds for the exact nonnegative history factors that
vanish at the aligned reference, including every kernel normalizer. -/
theorem sum_fluctuationFactor_bounds {β α : ℝ} (hβ : 0 ≤ β) (hα : 0 < α)
    (n j : ℕ) (V : Field n) (u : NoiseConfig n j) :
    (β * (confinementFactor α j)⁻¹ * noisePotential n j u ≤
      ∑ f : FactorIndex n j, fluctuationFactor n j β α V f u) ∧
    ((∑ f : FactorIndex n j, fluctuationFactor n j β α V f u) ≤
      β * upperCostFactor α * noisePotential n j u) := by
  let U := finestField n j (fixedRootMap n j V u)
  let R := referenceFamily n V (j+1)
  let P := fluctuationPlaquettes n j
  let g := fun p : Plaquette 4 (scaleIndex n (j+1)) => plaquetteAction p U
  constructor
  · have h := (historyCost_bounds n hβ hα.le j V (fixedRootMap n j V u)).1
    have he : historyAction n j α (V, fixedRootMap n j V u) =
        (∑ p, g p) + α * historyPenalty n j (V, fixedRootMap n j V u) := by
      simp only [historyAction, g, U, ContinuousMap.coe_mk, totalAction_apply, plaquetteAction_apply]
    rw [he] at h
    change _ ≤ fixedCost n j β α V u at h
    rw [fixedCost_eq_fluctuationFactors_add] at h
    have hs := sum_sdiff (f := g) (subset_univ P)
    change (∑ p ∈ univ \ P, g p) + (∑ p ∈ P, g p) = ∑ p, g p at hs
    rw [← hs] at h
    have hc := confinementFactor_pos hα j
    have hnoise : noisePotential n j u / confinementFactor α j ≤ fluctuationAction n j α V u :=
      (div_le_iff₀ hc).mpr (by
        rw [mul_comm]
        exact noise_le_fluctuationAction hα n j V u)
    have hl := mul_le_mul_of_nonneg_left hnoise hβ
    change β * (noisePotential n j u / confinementFactor α j) ≤
      β * ((∑ p ∈ P, g p) + α * historyPenalty n j (V, fixedRootMap n j V u)) at hl
    simp only [div_eq_mul_inv, mul_comm (noisePotential n j u), mul_assoc] at hl ⊢
    linarith only [h, hl]
  · rw [sum_fluctuationFactor_eq]
    have hS := sum_plaquetteAction_le_add_linkPotential U R P
    have hR : (∑ p ∈ P, plaquetteAction p R) = 0 := by
      apply sum_eq_zero
      intro p hp
      rw [plaquetteAction_apply, fluctuationPlaquettes_reference_flat n V j p hp,
        SU2WilsonAssembly.Periodic.potential_one]
    rw [hR, mul_zero, zero_add] at hS
    have hd := fixed_finest_distance_le_noise n j V u
    have hk := kernelFactor_sum_le_noise (mul_nonneg hα.le hβ) n j V u
    have hn : 0 ≤ 2 * (α*β) * (∑ e, potential (U e * (R e)⁻¹)) :=
      mul_nonneg (by positivity) (sum_nonneg (fun _ _ => (potential_bounds _).1))
    have hfin := mul_le_mul_of_nonneg_left (hS.trans
      (mul_le_mul_of_nonneg_left hd (by norm_num))) hβ
    unfold upperCostFactor
    linarith only [hfin, hk, hn]

section LogHessian

private lemma fluctuationAction_one (n j : ℕ) (α : ℝ) (V : Field n) :
    fluctuationAction n j α V 1 = 0 := by
  unfold fluctuationAction
  rw [finestField_fixed_one, fixedRootMap_one, historyPenalty_one, mul_zero, add_zero]
  apply sum_eq_zero
  intro p hp
  rw [plaquetteAction_apply, fluctuationPlaquettes_reference_flat n V j p hp,
    SU2WilsonAssembly.Periodic.potential_one]

lemma referenceFamily_chord_le (n : ℕ) (V : Field n) {θ : ℝ} (hθ : 0 ≤ θ)
    (hV : ∀ p : Plaquette 4 n, ‖quaternion (holonomy (fun i => V (linkAt p i))) - 1‖ ≤ θ) :
    ∀ j (p : Plaquette 4 (scaleIndex n j)),
      ‖quaternion (holonomy (fun i => referenceFamily n V j (linkAt p i))) - 1‖ ≤ θ := by
  intro j
  induction j with
  | zero => exact hV
  | succ j ih => intro p; exact fine_reference_chord (referenceFamily n V j) hθ ih p

private lemma fluctuationAction_ray_second_lower {α : ℝ} (hα : 0 < α) (n j : ℕ)
    (V : Field n) (A : HistoryTangent n j)
    (hreg : ContDiffAt ℝ 2 (fun t : ℝ =>
      fluctuationAction n j α V (fun i => expChart ((t • A) i))) 0) :
    (4 / (Real.pi^2 * confinementFactor α j)) * SU2HaarLaplace.coordinateMass A ≤
      deriv (deriv (fun t : ℝ => fluctuationAction n j α V (fun i => expChart ((t • A) i)))) 0 := by
  let F (t : ℝ) := fluctuationAction n j α V (fun i => expChart ((t • A) i))
  let C := confinementFactor α j
  have hC : 0 < C := confinementFactor_pos hα j
  have h0 : F 0 = 0 := by
    simp only [F, zero_smul, Pi.zero_apply, expChart_zero]
    exact fluctuationAction_one n j α V
  have hmin : IsLocalMin F 0 := Filter.Eventually.of_forall (fun t => by
    rw [h0]
    exact fluctuationAction_nonneg hα.le n j V _)
  have hlim := SU2HaarLaplace.tendsto_div_sq_of_contDiffAt hreg h0 hmin.deriv_eq_zero
  have hl : ∀ᶠ t : ℝ in 𝓝[Set.Ioi (0 : ℝ)] 0,
      (2/(Real.pi^2*C))*SU2HaarLaplace.coordinateMass A ≤ (t^2)⁻¹*F t := by
    filter_upwards [self_mem_nhdsWithin,
      (SU2HaarLaplace.logDomain_smul_eventually A).filter_mono nhdsWithin_le_nhds] with t ht hdom
    change 0 < t at ht
    have he := SU2HaarLaplace.coordinatePotential_expChart_lower hdom
    rw [SU2HaarLaplace.coordinateMass_smul] at he
    have hd : SU2HaarLaplace.coordinatePotential (fun i => expChart ((t • A) i)) ≤ C * F t :=
      noise_le_fluctuationAction hα n j V (fun i => expChart ((t • A) i))
    have hp := mul_le_mul_of_nonneg_left (he.trans hd)
      (div_nonneg (inv_nonneg.mpr (sq_nonneg t)) hC.le)
    have hleft : ((t^2)⁻¹/C)*((2/Real.pi^2)*(t^2*SU2HaarLaplace.coordinateMass A)) =
        (2/(Real.pi^2*C))*SU2HaarLaplace.coordinateMass A := by
      field_simp [ne_of_gt ht, ne_of_gt hC, Real.pi_ne_zero]
    have hright : ((t^2)⁻¹/C)*(C*F t) = (t^2)⁻¹*F t := by field_simp [ne_of_gt hC]
    rwa [hleft, hright] at hp
  have h := ge_of_tendsto hlim hl
  change (2/(Real.pi^2*C))*SU2HaarLaplace.coordinateMass A ≤ deriv (deriv F) 0/2 at h
  change (4/(Real.pi^2*C))*SU2HaarLaplace.coordinateMass A ≤ deriv (deriv F) 0
  calc
    _ = 2*((2/(Real.pi^2*C))*SU2HaarLaplace.coordinateMass A) := by ring
    _ ≤ 2*(deriv (deriv F) 0/2) := mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by ring

/-- Fixed-depth Hessian rate for curved retained fields. -/
def curvedHessianRate (α : ℝ) (j : ℕ) : ℝ :=
  4 / (Real.pi^2 * confinementFactor α j)

lemma curvedHessianRate_pos {α : ℝ} (hα : 0 < α) (j : ℕ) :
    0 < curvedHessianRate α j := by
  unfold curvedHessianRate
  positivity [Real.pi_pos, confinementFactor_pos hα j]

/-- Any selected sum of finest faces has a curvature contact bounded
using only the selected plaquettes touched by the supported direction. -/
theorem fixedChart_plaquetteSum_second_lower_on_support (n j : ℕ) (V : Field n)
    (P : Finset (Plaquette 4 (scaleIndex n (j+1)))) (S : Finset (NoiseIndex n j))
    (A : HistoryTangent n j)
    (hA : ∀ i ∉ S, A i = 0) {θ : ℝ} (hθ : 0 ≤ θ)
    (hV : ∀ p ∈ P, (∃ i ∈ S, i ∈ fineSupport n j p) →
        ‖quaternion (holonomy (fun i => referenceFamily n V (j + 1) (linkAt p i))) - 1‖ ≤ θ) :
    let F (t : ℝ) := ∑ p ∈ P, plaquetteAction p (finestField n j (fixedChart n j V (t • A)))
    ContDiffAt ℝ 2 F 0 ∧ -216*θ*SU2HaarLaplace.coordinateMass A ≤ deriv (deriv F) 0 := by
  intro F
  let k (t : ℝ) := fixedChart n j V (t • A)
  let U (t : ℝ) := finestField n j (k t)
  let amplitudes := fixedAmplitudes n j (fun i => 3*‖A i‖)
  let a := finestAmplitude n j amplitudes
  let f (p : Plaquette 4 (scaleIndex n (j+1))) (t : ℝ) :=
    if p ∈ P then potential (holonomy (fun i => U t (linkAt p i))) else 0
  have hj : RelativeHistoryJet n j k (fixedRay n j V A) amplitudes 0 := by
    have h := relative_fixedChart_ray n j V 0 A (le_refl (0 : ℝ)) (by norm_num)
      (fun _ => by simp)
    simpa only [zero_add, mul_zero] using h
  have hU0 : U 0 = referenceFamily n V (j+1) := by
    simp only [U, k, zero_smul, fixedChart_zero, referenceFamily_eq_finest_one]
  have hJ (p : Plaquette 4 (scaleIndex n (j+1))) := relativeUnitCurveJet_holonomy U
    (fun t => finestField n j (fixedRay n j V A t)) a (fun e => hj.finest e) p
  have hf (p : Plaquette 4 (scaleIndex n (j+1))) : ContDiffAt ℝ 2 (f p) 0 := by
    dsimp only [f]
    split_ifs
    · exact (contDiff_potential _ (hJ p).left.smooth).contDiffAt
    · exact contDiffAt_const
  have hC (p : Plaquette 4 (scaleIndex n (j+1))) :
      -θ*(∑ i : Fin 4, a (linkAt p i))^2 ≤ deriv (deriv (f p)) 0 := by
    dsimp only [f]
    split_ifs with hp
    · by_cases ht : p ∈ touchedPlaquettes n j S
      · apply potential_second_lower (hJ p).left
        rw [hU0]
        exact hV p hp (mem_filter.mp ht).2
      · have he : (fun t : ℝ => potential (holonomy (fun i => U t (linkAt p i)))) =
            fun _ => potential (holonomy (fun i => referenceFamily n V (j+1) (linkAt p i))) := by
          funext t
          have hu : ∀ i ∉ S, expChart ((t • A) i) = 1 := by
            intro i hi
            simp only [Pi.smul_apply, hA i hi, smul_zero, expChart_zero]
          simpa only [plaquetteAction_apply, U, k, fixedChart] using
            untouched_action_eq n j V S (fun i => expChart ((t • A) i)) hu p ht
        rw [he, deriv_const', deriv_const]
        simpa only [neg_mul] using neg_nonpos.mpr (mul_nonneg hθ
          (sq_nonneg (∑ i : Fin 4, a (linkAt p i))))
    · simp only [deriv_const', deriv_const]
      simpa only [neg_mul] using neg_nonpos.mpr (mul_nonneg hθ
        (sq_nonneg (∑ i : Fin 4, a (linkAt p i))))
  have ha : (∑ p : Plaquette 4 (scaleIndex n (j+1)), (∑ i : Fin 4, a (linkAt p i))^2) ≤
      216*SU2HaarLaplace.coordinateMass A := by
    calc
      _ ≤ ∑ p : Plaquette 4 (scaleIndex n (j+1)), 4 * ∑ i : Fin 4, a (linkAt p i)^2 := by
        apply sum_le_sum
        intro p _
        simpa only [card_univ, Fintype.card_fin, Nat.cast_ofNat] using
          sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i : Fin 4 => a (linkAt p i))
      _ = 24 * MaxwellAveragedGap.mass a := by
        rw [←mul_sum, SU2WilsonAveragedCurvature.sum_linkAt_total (fun e => a e^2)]
        unfold MaxwellAveragedGap.mass
        ring
      _ ≤ 24 * historyAmplitudeMass n j amplitudes :=
        mul_le_mul_of_nonneg_left (finestAmplitude_mass_le n j amplitudes) (by norm_num)
      _ = _ := by dsimp only [amplitudes]; rw [fixedAmplitudes_three_mass]; ring
  have hF : F = fun t : ℝ => ∑ p, f p t := by
    funext t
    simp only [F, f, U, k, plaquetteAction_apply, ← sum_filter, filter_univ_mem]
  rw [hF]
  refine ⟨ContDiffAt.sum (fun p _ => hf p), ?_⟩
  rw [deriv2_sum f hf]
  have h := sum_le_sum (fun p (_ : p ∈ univ) => hC p)
  simp only [←mul_sum] at h
  have hθa := mul_le_mul_of_nonneg_left ha hθ
  linarith only [h, hθa]

/-- The aligned classical Hessian on a root mask uses curvature bounds
on the inherited plaquettes touched by that mask. -/
theorem fixedChartAction_curved_second_lower_on_support {α : ℝ} (hα : 0 < α) (n j : ℕ)
    (V : Field n) (S : Finset (NoiseIndex n j)) (A : HistoryTangent n j)
    (hA : ∀ i ∉ S, A i = 0) {θ : ℝ} (hθ : 0 ≤ θ)
    (hV : ∀ p : Plaquette 4 (scaleIndex n (j + 1)), p ∉ fluctuationPlaquettes n j →
      (∃ i ∈ S, i ∈ fineSupport n j p) →
        ‖quaternion (holonomy (fun i => referenceFamily n V (j + 1) (linkAt p i))) - 1‖ ≤ θ) :
    (curvedHessianRate α j - 216*θ)*SU2HaarLaplace.coordinateMass A ≤
      deriv (deriv (fun t : ℝ => fixedChartAction n j α V (t • A))) 0 := by
  let U (t : ℝ) := finestField n j (fixedChart n j V (t • A))
  let F (t : ℝ) := ∑ p ∈ univ \ fluctuationPlaquettes n j, plaquetteAction p (U t)
  let E (t : ℝ) := fluctuationAction n j α V (fun i => expChart ((t • A) i))
  have hP (p) (hp : p ∈ univ \ fluctuationPlaquettes n j) :=
    hV p (mem_sdiff.mp hp).2
  obtain ⟨hf, hContact⟩ := fixedChart_plaquetteSum_second_lower_on_support n j V
    (univ \ fluctuationPlaquettes n j) S A hA hθ hP
  have hsplit (t : ℝ) : fixedChartAction n j α V (t • A) = E t + F t := by
    unfold fixedChartAction historyAction E fluctuationAction
    change SU2WilsonAssembly.ScaleTwo.totalAction _ (U t) + _ =
      (∑ p ∈ fluctuationPlaquettes n j, plaquetteAction p (U t)) + _ + F t
    have he : SU2WilsonAssembly.ScaleTwo.totalAction _ (U t) =
        (∑ p ∈ fluctuationPlaquettes n j, plaquetteAction p (U t)) + F t := by
      rw [totalAction_apply, ← sum_sdiff (subset_univ (fluctuationPlaquettes n j))]
      simp only [F, plaquetteAction_apply, add_comm]
    rw [he]
    simp only [fixedChart]
    ring
  have hReg : ContDiffAt ℝ 2 (fun t : ℝ => fixedChartAction n j α V (t • A)) 0 := by
    simpa only [zero_add] using (fixedChartAction_regular n j V 0 A (le_refl (0:ℝ))
      (by norm_num) (fun _ => by simp))
  have hE : ContDiffAt ℝ 2 E 0 := by
    have he : E = fun t => fixedChartAction n j α V (t • A) - F t :=
      funext (fun t => by rw [hsplit]; ring)
    rw [he]
    exact hReg.sub hf
  have hFluct := fluctuationAction_ray_second_lower hα n j V A hE
  change curvedHessianRate α j*SU2HaarLaplace.coordinateMass A ≤ deriv (deriv E) 0 at hFluct
  rw [funext hsplit, deriv_deriv_add_of_contDiffAt hE hf]
  linarith only [hFluct, hContact]

/-- Uniform retained curvature gives the aligned classical Hessian reserve
on the full root set. -/
theorem fixedChartAction_curved_second_lower {α : ℝ} (hα : 0 < α) (n j : ℕ)
    (V : Field n) (A : HistoryTangent n j) {θ : ℝ} (hθ : 0 ≤ θ)
    (hV : ∀ p : Plaquette 4 n, ‖quaternion (holonomy (fun i => V (linkAt p i))) - 1‖ ≤ θ) :
    (curvedHessianRate α j - 216*θ)*SU2HaarLaplace.coordinateMass A ≤
      deriv (deriv (fun t : ℝ => fixedChartAction n j α V (t • A))) 0 :=
  fixedChartAction_curved_second_lower_on_support hα n j V univ A (by simp) hθ
    (fun p _ _ => referenceFamily_chord_le n V hθ hV (j+1) p)

/-- The logarithmic Hamiltonian on a supported direction requires the
inherited curvature guard only on the plaquettes read by that direction. -/
theorem fixedLogHamiltonian_curved_second_lower_on_support {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (n j : ℕ) (V : Field n) (S : Finset (NoiseIndex n j)) (B A : HistoryTangent n j)
    (hA : ∀ i ∉ S, A i = 0) {θ r : ℝ}
    (hθ : 0 ≤ θ) (hr : 0 ≤ r) (hrsmall : r ≤ 1/66) (hB : ∀ i, ‖B i‖ ≤ r)
    (hV : ∀ p : Plaquette 4 (scaleIndex n (j + 1)), p ∉ fluctuationPlaquettes n j →
      (∃ i ∈ S, i ∈ fineSupport n j p) →
        ‖quaternion (holonomy (fun i => referenceFamily n V (j + 1) (linkAt p i))) - 1‖ ≤ θ) :
    (β*(curvedHessianRate α j - 216*θ - 16777216*(1+α)*r) - (4194304+64*Real.exp 2)) *
      SU2HaarLaplace.coordinateMass A ≤
      deriv (deriv (fun t : ℝ => fixedLogHamiltonian n j β α V (B+t • A))) 0 := by
  have hc := fixedChartAction_curved_second_lower_on_support hα n j V S A hA hθ hV
  have hv := abs_le.mp (fixedChartAction_hessian_variation hα.le n j V B A hr hrsmall hB)
  have he := abs_le.mp (fixedLogHamiltonian_second_error n j (mul_nonneg hα.le hβ) V B A hr hrsmall hB)
  have hm := mul_le_mul_of_nonneg_left hc hβ
  have hvar := mul_le_mul_of_nonneg_left hv.1 hβ
  nlinarith only [hm, hvar, he.1]

/-- The logarithmic Hamiltonian with its kernel normalizers and Haar
Jacobian, at a field with uniformly bounded retained curvature. -/
theorem fixedLogHamiltonian_curved_second_lower {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (n j : ℕ) (V : Field n) (B A : HistoryTangent n j) {θ r : ℝ}
    (hθ : 0 ≤ θ) (hr : 0 ≤ r) (hrsmall : r ≤ 1/66) (hB : ∀ i, ‖B i‖ ≤ r)
    (hV : ∀ p : Plaquette 4 n, ‖quaternion (holonomy (fun i => V (linkAt p i))) - 1‖ ≤ θ) :
    (β*(curvedHessianRate α j - 216*θ - 16777216*(1+α)*r) - (4194304+64*Real.exp 2)) *
      SU2HaarLaplace.coordinateMass A ≤
      deriv (deriv (fun t : ℝ => fixedLogHamiltonian n j β α V (B+t • A))) 0 :=
  fixedLogHamiltonian_curved_second_lower_on_support hα hβ n j V univ B A (by simp)
    hθ hr hrsmall hB (fun p _ _ => referenceFamily_chord_le n V hθ hV (j + 1) p)

def curvedRegularRadius (α : ℝ) (j : ℕ) : ℝ :=
  min (1/128) (curvedHessianRate α j/(8*16777216*(1+α)))

lemma curvedRegularRadius_pos {α : ℝ} (hα : 0 < α) (j : ℕ) :
    0 < curvedRegularRadius α j := by
  unfold curvedRegularRadius
  exact lt_min (by norm_num) (div_pos (curvedHessianRate_pos hα j) (by positivity))

/-- The positive log-chart gap on a given root support, with the same
depth-dependent radius and rate. -/
theorem fixedLogHamiltonian_curved_gap_on_support {α β : ℝ} (hα : 0 < α) (j : ℕ)
    (hβ : 4*(4194304+64*Real.exp 2)/curvedHessianRate α j ≤ β)
    (n : ℕ) (V : Field n) (S : Finset (NoiseIndex n j)) (B A : HistoryTangent n j)
    (hA : ∀ i ∉ S, A i = 0)
    (hB : ∀ i, ‖B i‖ ≤ curvedRegularRadius α j)
    (hV : ∀ p : Plaquette 4 (scaleIndex n (j + 1)), p ∉ fluctuationPlaquettes n j →
      (∃ i ∈ S, i ∈ fineSupport n j p) →
        ‖quaternion (holonomy (fun i => referenceFamily n V (j + 1) (linkAt p i))) - 1‖ ≤
          curvedHessianRate α j/1728) :
    (β*curvedHessianRate α j/2)*SU2HaarLaplace.coordinateMass A ≤
      deriv (deriv (fun t : ℝ => fixedLogHamiltonian n j β α V (B+t • A))) 0 := by
  have hγ := curvedHessianRate_pos hα j
  have hρ := curvedRegularRadius_pos hα j
  have hβ0 : 0 ≤ β := (div_nonneg (by positivity) hγ.le).trans hβ
  have hρ1 : curvedRegularRadius α j ≤ 1/66 :=
    (min_le_left (1/128:ℝ) _).trans (by norm_num)
  have hρ2 := (le_div_iff₀ (show 0 < 8*16777216*(1+α) by positivity)).mp
    (min_le_right (1/128:ℝ) (curvedHessianRate α j/(8*16777216*(1+α))))
  change curvedRegularRadius α j*(8*16777216*(1+α)) ≤ curvedHessianRate α j at hρ2
  have ht := (div_le_iff₀ hγ).mp hβ
  apply le_trans _ (fixedLogHamiltonian_curved_second_lower_on_support hα hβ0 n j V S B A hA
    (div_nonneg hγ.le (by norm_num)) hρ.le hρ1 hB hV)
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg (fun _ _ => sq_nonneg _))
  nlinarith only [ht, mul_le_mul_of_nonneg_left hρ2 hβ0]

/-- The positive log-chart gap at uniformly bounded retained curvature. -/
theorem fixedLogHamiltonian_curved_gap {α β : ℝ} (hα : 0 < α) (j : ℕ)
    (hβ : 4*(4194304+64*Real.exp 2)/curvedHessianRate α j ≤ β)
    (n : ℕ) (V : Field n) (B A : HistoryTangent n j)
    (hB : ∀ i, ‖B i‖ ≤ curvedRegularRadius α j)
    (hV : ∀ p : Plaquette 4 n, ‖quaternion (holonomy (fun i => V (linkAt p i))) - 1‖ ≤
      curvedHessianRate α j/1728) :
    (β*curvedHessianRate α j/2)*SU2HaarLaplace.coordinateMass A ≤
      deriv (deriv (fun t : ℝ => fixedLogHamiltonian n j β α V (B+t • A))) 0 :=
  fixedLogHamiltonian_curved_gap_on_support hα j hβ n V univ B A (by simp) hB
    (fun p _ _ => referenceFamily_chord_le n V
      (div_nonneg (curvedHessianRate_pos hα j).le (by norm_num)) hV (j + 1) p)

end LogHessian

end Mettapedia.QuantumTheory.YangMills.WilsonHistoryLocalConfinement
