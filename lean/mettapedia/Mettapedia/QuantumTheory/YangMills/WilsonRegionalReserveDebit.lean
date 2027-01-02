/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonPhysicalWindowCompensation
import Mettapedia.QuantumTheory.YangMills.WilsonKineticWindingSources

/-!
# The selected physical source behind a regional cutoff price

Every marked bad cell supplies a distinct base contribution to the
actual squared-chord source. Moving that source into the partition
gives a price per marked cell, with the tilted partition kept explicit.
For adjacent levels, one reserve controls both selected physical sums
using just the contributing outgoing mismatch rows and the older cost.
At fixed next retention, both sources can also be absorbed into the
exact completed reference plaquette coefficients, keeping all winding squares.
-/

noncomputable section
set_option autoImplicit false

open Finset MeasureTheory

namespace Mettapedia.QuantumTheory.YangMills.WilsonRegionalReserveDebit

open StrongCouplingCrossing (Site)
open WilsonDyadicGeometry (doubleIndex)
open SU2WilsonAveragedBlock (Field)
open WilsonPhysicalWindowCompensation

def markedCurvature {n : ℕ} (M : Finset (Site 4 (doubleIndex n)))
    (U : Field (doubleIndex n)) : ℝ :=
  ∑ x ∈ M, centerCurvature x U

/-- The literal bad factors admit a deterministic price against the
literal face source. Shared links need no independence assumption. -/
theorem prod_cellBad_le_tilt {n : ℕ} {θ v : ℝ} (hθ : 0 < θ) (hv : 0 ≤ v)
    (M : Finset (Site 4 (doubleIndex n))) (U : Field (doubleIndex n)) :
    (∏ x ∈ M, cellBad θ x U) ≤
      Real.exp (-(v * (θ / 2) ^ 2 * M.card) + v * markedCurvature M U) := by
  have h (x : Site 4 (doubleIndex n)) :
      cellBad θ x U ≤ Real.exp (-(v * (θ / 2) ^ 2) + v * centerCurvature x U) := by
    by_cases hx : cellBad θ x U = 0
    · rw [hx]
      exact Real.exp_nonneg _
    obtain ⟨p, hp, hpθ⟩ := half_threshold_of_cellBad_ne_zero hθ x U hx
    have hface : (θ / 2) ^ 2 ≤ faceChord p U ^ 2 :=
      (sq_le_sq₀ (by positivity) (by exact norm_nonneg _)).mpr hpθ.le
    have hc : (θ / 2) ^ 2 ≤ centerCurvature x U :=
      hface.trans (single_le_sum (fun q _ => sq_nonneg (faceChord q U)) hp)
    exact (cellBad_bounds θ x U).2.trans (Real.one_le_exp (by
      linarith only [mul_le_mul_of_nonneg_left hc hv]))
  have hp := prod_le_prod₀ (s := M) (fun x _ => (cellBad_bounds θ x U).1) (fun x _ => h x)
  have hs : (∑ x ∈ M, (-(v * (θ / 2) ^ 2) + v * centerCurvature x U)) =
      -(v * (θ / 2) ^ 2 * M.card) + v * markedCurvature M U := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    unfold markedCurvature
    ring
  rwa [← Real.exp_sum, hs] at hp

/-- Integrating the actual cutoff price retains precisely the selected
physical-source partition of the same weighted law. -/
theorem badMass_le_tiltedMass {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {θ v : ℝ} (hθ : 0 < θ) (hv : 0 ≤ v)
    (μ : Measure Ω) (M : Finset (Site 4 (doubleIndex n)))
    (U : Ω → Field (doubleIndex n)) (W : Ω → ℝ) (hW : ∀ ω, 0 ≤ W ω)
    (hbad : Integrable (fun ω => (∏ x ∈ M, cellBad θ x (U ω)) * W ω) μ)
    (htilt : Integrable (fun ω => Real.exp (v * markedCurvature M (U ω)) * W ω) μ) :
    (∫ ω, (∏ x ∈ M, cellBad θ x (U ω)) * W ω ∂μ) ≤
      Real.exp (-(v * (θ / 2) ^ 2 * M.card)) *
        ∫ ω, Real.exp (v * markedCurvature M (U ω)) * W ω ∂μ := by
  rw [← integral_const_mul]
  apply integral_mono hbad (htilt.const_mul _)
  intro ω
  have hp := mul_le_mul_of_nonneg_right (prod_cellBad_le_tilt hθ hv M (U ω)) (hW ω)
  rwa [Real.exp_add, mul_assoc] at hp

/-- A normalized physical birth bound keeps the minimum debit explicit.
The scalar comparison spends `a` on the actual tilted partition and
`r` on the reference ratio after its debit `d`. -/
theorem badMass_div_reference_mul_exp_neg_le {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {θ v Λ Z₀ Z₁ a r d : ℝ} (hθ : 0 < θ) (hv : 0 ≤ v) (hΛ : 0 < Λ) (hZ₀ : 0 < Z₀)
    (μ : Measure Ω) (M : Finset (Site 4 (doubleIndex n)))
    (U : Ω → Field (doubleIndex n)) (W : Ω → ℝ) (hW : ∀ ω, 0 ≤ W ω)
    (hbad : Integrable (fun ω => (∏ x ∈ M, cellBad θ x (U ω)) * W ω) μ)
    (htilt : Integrable (fun ω => Real.exp (v * markedCurvature M (U ω)) * W ω) μ)
    (ha : (∫ ω, Real.exp (v * markedCurvature M (U ω)) * W ω ∂μ) ≤ Real.exp a * (Λ * Z₁))
    (hr : Z₁ * Real.exp (-d) ≤ Real.exp r * Z₀) :
    (∫ ω, (∏ x ∈ M, cellBad θ x (U ω)) * W ω ∂μ) / (Λ * Z₀) * Real.exp (-d) ≤
      Real.exp (-(v * (θ / 2) ^ 2 * M.card) + a + r) := by
  have hmass := (badMass_le_tiltedMass hθ hv μ M U W hW hbad htilt).trans
    (mul_le_mul_of_nonneg_left ha (Real.exp_pos _).le)
  calc
    _ ≤ (Real.exp (-(v * (θ / 2) ^ 2 * M.card)) * (Real.exp a * (Λ * Z₁))) /
        (Λ * Z₀) * Real.exp (-d) := by gcongr
    _ = Real.exp (-(v * (θ / 2) ^ 2 * M.card) + a) * (Z₁ * Real.exp (-d) / Z₀) := by
      rw [Real.exp_add]
      field_simp
    _ ≤ Real.exp (-(v * (θ / 2) ^ 2 * M.card) + a) * Real.exp r := by
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hZ₀).mpr hr) (Real.exp_pos _).le
    _ = _ := (Real.exp_add _ _).symm

open StrongCouplingCrossing (Plaquette Link support linkAt holonomy)
open SU2WilsonCoordinates (quaternion)

set_option maxHeartbeats 800000 in
/-- Bound the physical insertion by its reference curvature and the
squared chord displacements of the four ordered reads of each face. -/
theorem markedCurvature_le_reference_add_chordDisplacement {n : ℕ}
    (M : Finset (Site 4 (doubleIndex n))) (U W : Field (doubleIndex n)) :
    markedCurvature M U ≤ 2 * markedCurvature M W +
      8 * ∑ x ∈ M, ∑ p ∈ cellPlaquettes x, ∑ i : Fin 4,
        ‖quaternion (U (linkAt p i)) - quaternion (W (linkAt p i))‖ ^ 2 := by
  let d (p : Plaquette 4 (doubleIndex n)) (i : Fin 4) : ℝ :=
    ‖quaternion (U (linkAt p i)) - quaternion (W (linkAt p i))‖
  have hface (p : Plaquette 4 (doubleIndex n)) :
      faceChord p U ^ 2 ≤ 2 * faceChord p W ^ 2 + 8 * ∑ i, d p i ^ 2 := by
    let u := quaternion (holonomy (fun i => U (linkAt p i)))
    let w := quaternion (holonomy (fun i => W (linkAt p i)))
    have hd : ‖u - w‖ ≤ ∑ i, d p i := by
      simpa only [u, w, d, WilsonRegionalMinimum.chordDistance] using
        WilsonRegionalSourceErasure.holonomy_distance
          (fun i => U (linkAt p i)) (fun i => W (linkAt p i))
    have hchord : faceChord p U ≤ faceChord p W + ∑ i, d p i := by
      change ‖u - 1‖ ≤ ‖w - 1‖ + ∑ i, d p i
      calc
        _ = ‖(w - 1) + (u - w)‖ := congrArg norm (by abel)
        _ ≤ ‖w - 1‖ + ‖u - w‖ := norm_add_le _ _
        _ ≤ _ := by linarith only [hd]
    have hsum : (∑ i, d p i) ^ 2 ≤ 4 * ∑ i, d p i ^ 2 := by
      simpa using (sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin 4))) (f := d p))
    have hsum_nonneg : 0 ≤ ∑ i, d p i := sum_nonneg (fun _ _ => norm_nonneg _)
    calc
      _ ≤ (faceChord p W + ∑ i, d p i) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) hsum_nonneg)).mpr hchord
      _ ≤ 2 * faceChord p W ^ 2 + 2 * (∑ i, d p i) ^ 2 := by
        nlinarith only [sq_nonneg (faceChord p W - ∑ i, d p i)]
      _ ≤ _ := by linarith only [hsum]
  unfold markedCurvature centerCurvature
  calc
    _ ≤ ∑ x ∈ M, ∑ p ∈ cellPlaquettes x, (2 * faceChord p W ^ 2 + 8 * ∑ i, d p i ^ 2) :=
      sum_le_sum (fun _ _ => sum_le_sum (fun p _ => hface p))
    _ = _ := by simp only [d, sum_add_distrib, ← mul_sum]

open SU2WilsonBlockIntegration (potential)
open SU2WilsonAveragedCurvature (softGap softGap_nonneg)
open SU2WilsonAveragedPaths (mean norm_mean_le)
open SU2WilsonAveragedClassical (relativeKernelCost relativeKernelCost_ge)
open SU2WilsonAveragedLaplace (History historyAction historyCost historyCost_bounds)
open SU2WilsonAveragedStability (localHistoryCoercivity localHistoryCoercivity_pos
  historyAction_extensive_lower)
open SU2WilsonAssembly.ScaleTwo (totalAction totalAction_apply totalAction_nonneg
  plaquetteAction plaquetteAction_apply)
open WilsonAveragedSmallLarge (energyWitnessCost energyWitnessCost_pos coarse_energy_selected_le)
open WilsonKineticWinding (integerEnergy integerEnergy_mono integerEnergy_upper integerEnergy_nonneg)
open WilsonKineticWindingSources (integerEnergyUpper_le)
open WilsonKineticResponse (sourceRate sourceRate_mul_upper energyUpper)

private lemma winding_source_le_kinetic {n j : ℕ} {β β' t : ℝ}
    (hβ' : 0 ≤ β') (hβ : β' ≤ β) (ht : 0 ≤ t) (htmax : t ≤ sourceRate)
    (U : Field n) (T : Finset (Plaquette 4 n)) :
    t * β' * integerEnergy j T U ≤ β * (localHistoryCoercivity 4 / 16 * totalAction n U) := by
  have hS := totalAction_nonneg n U
  have hE := (integerEnergy_mono j (subset_univ T) U).trans
    ((integerEnergy_upper j U).trans (mul_le_mul_of_nonneg_right integerEnergyUpper_le hS))
  have hRate : 0 ≤ sourceRate := ht.trans htmax
  calc
    _ ≤ (sourceRate * β) * (energyUpper * totalAction n U) :=
      mul_le_mul (mul_le_mul htmax hβ hβ' hRate) hE
        (integerEnergy_nonneg j T U) (mul_nonneg hRate (hβ'.trans hβ))
    _ = β * ((sourceRate * energyUpper) * totalAction n U) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right sourceRate_mul_upper hS)
      (hβ'.trans hβ)

def adjacentEnergyRate : ℝ :=
  min (localHistoryCoercivity 4 / (2 * (1 + energyWitnessCost))) (1 / 256)

attribute [local irreducible] SU2WilsonAveragedStability.localHistoryCoercivity

theorem adjacentEnergyRate_pos : 0 < adjacentEnergyRate :=
  lt_min (div_pos (localHistoryCoercivity_pos (by norm_num)) (by positivity [energyWitnessCost_pos]))
    (by norm_num)

/-- Both selected face sums are paid by the exact older cost and the
specified outgoing rows. The source is the complete selected integer
energy. The rate precedes the history length. -/
theorem adjacent_selected_energy_le {n j : ℕ} {β β' t : ℝ}
    (hβ' : 0 ≤ β') (hβ : β' ≤ β) (ht : 0 ≤ t) (htmax : t ≤ sourceRate)
    (U : Field (doubleIndex n)) (V : Field n) (h : History (doubleIndex n) j)
    (P T : Finset (Plaquette 4 (doubleIndex n))) (Qc : Finset (Plaquette 4 n))
    (L : Finset (Link 4 n)) (hL : Qc.biUnion support ⊆ L) :
    β * adjacentEnergyRate *
      ((∑ p ∈ P, potential (holonomy (fun i => U (linkAt p i)))) +
        ∑ p ∈ Qc, potential (holonomy (fun i => V (linkAt p i)))) ≤
      historyCost (doubleIndex n) j β 4 (U, h) +
        (∑ l ∈ L, relativeKernelCost (4 * β) (mean U l) (V l)) -
          t * β' * integerEnergy j T U := by
  let S := totalAction (doubleIndex n) U
  let N := ∑ l ∈ L, softGap V U l
  let A := ∑ p ∈ P, potential (holonomy (fun i => U (linkAt p i)))
  let B := ∑ p ∈ Qc, potential (holonomy (fun i => V (linkAt p i)))
  have hb : 0 ≤ β := hβ'.trans hβ
  have hS : 0 ≤ S := totalAction_nonneg _ U
  have hN : 0 ≤ N := sum_nonneg (fun l _ => softGap_nonneg V U l)
  have hA : A ≤ S := by
    rw [show S = _ from totalAction_apply _ U]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ P) (fun q _ _ =>
      (SU2WilsonBlockIntegration.potential_bounds _).1)
  have hB : B ≤ energyWitnessCost * S + 1024 * N := by
    have h1 := coarse_energy_selected_le Qc V U
    have h2 : (∑ q ∈ Qc.biUnion WilsonAveragedSmallLarge.backwardPlaquettes,
        potential (holonomy (fun i => U (linkAt q i)))) ≤ S := by
      rw [show S = _ from totalAction_apply _ U]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun q _ _ =>
        (SU2WilsonBlockIntegration.potential_bounds _).1)
    have h3 : (∑ l ∈ Qc.biUnion support, softGap V U l) ≤ N :=
      sum_le_sum_of_subset_of_nonneg hL (fun l _ _ => softGap_nonneg V U l)
    exact h1.trans (add_le_add (mul_le_mul_of_nonneg_left h2 energyWitnessCost_pos.le)
      (mul_le_mul_of_nonneg_left h3 (by norm_num)))
  have ho : β * (localHistoryCoercivity 4 * S) ≤ historyCost (doubleIndex n) j β 4 (U, h) :=
    (mul_le_mul_of_nonneg_left (historyAction_extensive_lower (by norm_num) _ j (U, h)) hb).trans
      (historyCost_bounds _ hb (by norm_num) j U h).1
  have hk : (4 * β) * N ≤ ∑ l ∈ L, relativeKernelCost (4 * β) (mean U l) (V l) := by
    dsimp [N]
    rw [mul_sum]
    exact sum_le_sum (fun l _ => relativeKernelCost_ge (by positivity) (norm_mean_le U l) (V l))
  have hs : t * β' * integerEnergy j T U ≤ β * (localHistoryCoercivity 4 / 16 * S) := by
    exact winding_source_le_kinetic hβ' hβ ht htmax U T
  have hr₁ : adjacentEnergyRate * (1 + energyWitnessCost) ≤ localHistoryCoercivity 4 / 2 := by
    have hd : 0 < 2 * (1 + energyWitnessCost) := by positivity [energyWitnessCost_pos]
    have hmin : adjacentEnergyRate ≤ localHistoryCoercivity 4 / (2 * (1 + energyWitnessCost)) :=
      min_le_left _ _
    have hp := (le_div_iff₀ hd).mp hmin
    linarith only [hp]
  have hr₂ : adjacentEnergyRate * 1024 ≤ 4 := by
    calc
      _ ≤ (1 / 256 : ℝ) * 1024 :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by norm_num)
      _ = _ := by norm_num
  have hselected : A + B ≤ (1 + energyWitnessCost) * S + 1024 * N := by
    linarith only [hA, hB]
  have hr := mul_le_mul_of_nonneg_left hselected adjacentEnergyRate_pos.le
  have h1 := mul_le_mul_of_nonneg_right hr₁ hS
  have h2 := mul_le_mul_of_nonneg_right hr₂ hN
  have hcharge : adjacentEnergyRate * (A + B) ≤ localHistoryCoercivity 4 / 2 * S + 4 * N := by
    nlinarith only [hr, h1, h2]
  change β * adjacentEnergyRate * (A + B) ≤ _
  have hpaid := mul_le_mul_of_nonneg_left hcharge hb
  have hpos : 0 ≤ β * (localHistoryCoercivity 4 * S) :=
    mul_nonneg hb (mul_nonneg (localHistoryCoercivity_pos (by norm_num)).le hS)
  nlinarith only [hpaid, ho, hk, hs, hpos]

/-- The two current sources and a retained curvature restoration spend
fixed fractions of the same three-kernel classical action. -/
theorem three_kernel_restoration_reserve (n j : ℕ) {β β' t : ℝ}
    (hβ' : 0 ≤ β') (hβ : β' ≤ β) (ht : 0 ≤ t) (htmax : t ≤ sourceRate)
    (V : Field n) (U : Field (doubleIndex n)) (Y : Field (doubleIndex (doubleIndex n)))
    (X : Field (doubleIndex (doubleIndex (doubleIndex n))))
    (T : Finset (Plaquette 4 (doubleIndex n)))
    (z : Plaquette 4 (doubleIndex n) → ℝ) (w : Plaquette 4 n → ℝ)
    (hz : ∀ p, z p ≤ localHistoryCoercivity 4 / 64)
    (hw : ∀ p, w p ≤ localHistoryCoercivity 4 / 32) :
    (7 / 8 : ℝ) * β * historyAction n 2 4 (V, (X, (Y, U))) ≤
      historyCost n 2 β 4 (V, (X, (Y, U))) - t * β' * integerEnergy j T U -
        2 * β * (∑ p, z p * plaquetteAction p U) - β * (∑ p, w p * plaquetteAction p V) := by
  let A := historyAction n 2 4 (V, (X, (Y, U)))
  let B := historyAction (doubleIndex n) 1 4 (U, (X,Y))
  let κ := localHistoryCoercivity 4
  have hsplit : A = B + 4 * SU2WilsonAveragedClassical.softPenalty V U := by
    let E := totalAction (doubleIndex (doubleIndex (doubleIndex n))) X
    change E + 4 * (SU2WilsonAveragedClassical.softPenalty Y X +
      (SU2WilsonAveragedClassical.softPenalty U Y + SU2WilsonAveragedClassical.softPenalty V U)) =
      E + 4 * (SU2WilsonAveragedClassical.softPenalty Y X +
        SU2WilsonAveragedClassical.softPenalty U Y) + 4 * SU2WilsonAveragedClassical.softPenalty V U
    ring
  have hBA : B ≤ A := by
    rw [hsplit]
    have h := SU2WilsonAveragedClassical.softPenalty_nonneg V U
    linarith only [h]
  have hU : κ * totalAction (doubleIndex n) U ≤ A :=
    (historyAction_extensive_lower (by norm_num : (0 : ℝ) < 4)
      (doubleIndex n) 1 (U,(X,Y))).trans hBA
  have hV : κ * totalAction n V ≤ A :=
    historyAction_extensive_lower (by norm_num : (0 : ℝ) < 4) n 2 (V,(X,(Y,U)))
  have hb := hβ'.trans hβ
  have hCost : β * A ≤ historyCost n 2 β 4 (V,(X,(Y,U))) :=
    (historyCost_bounds n hb (by norm_num : (0 : ℝ) ≤ 4) 2 V (X,(Y,U))).1
  have hzsum : (∑ p, z p * plaquetteAction p U) ≤ (κ / 64) * totalAction (doubleIndex n) U := by
    rw [totalAction_apply, mul_sum]
    apply Finset.sum_le_sum
    intro p _
    rw [plaquetteAction_apply]
    exact mul_le_mul_of_nonneg_right (hz p) (SU2WilsonBlockIntegration.potential_bounds _).1
  have hwsum : (∑ p, w p * plaquetteAction p V) ≤ (κ / 32) * totalAction n V := by
    rw [totalAction_apply, mul_sum]
    apply Finset.sum_le_sum
    intro p _
    rw [plaquetteAction_apply]
    exact mul_le_mul_of_nonneg_right (hw p) (SU2WilsonBlockIntegration.potential_bounds _).1
  have hwind : t * β' * integerEnergy j T U ≤ β * (κ / 16 * totalAction (doubleIndex n) U) :=
    winding_source_le_kinetic hβ' hβ ht htmax U T
  change (7 / 8 : ℝ) * β * A ≤ _
  nlinarith only [hCost, hwind, mul_le_mul_of_nonneg_left hU hb,
    mul_le_mul_of_nonneg_left hV hb, mul_le_mul_of_nonneg_left hzsum hb,
    mul_le_mul_of_nonneg_left hwsum hb]

section CompletedReference

open scoped Quaternion
open WilsonKineticReference (wilsonReserve wilsonReserve_pos)
open WilsonKineticWinding (integerEnergyTerm integerRow)

variable {n : ℕ}

/-- The selected winding source rescales the complete energy at its
anchors, including the transported winding squares. -/
def windingSourceWeight (t : ℝ) (T : Finset (Plaquette 4 n)) (p : Plaquette 4 n) : ℝ :=
  if p ∈ T then 1 - t else 1

/-- The additional squared-chord source changes just the Wilson coefficient.
The factor two is the relation between the squared unit-quaternion chord
and the Wilson plaquette potential. -/
def referencePlaquetteWeight (β β' t z : ℝ) (T P : Finset (Plaquette 4 n))
    (p : Plaquette 4 n) : ℝ :=
  β' * windingSourceWeight t T p * wilsonReserve - if p ∈ P then 2 * z * β else 0

theorem referencePlaquetteWeight_bounds {β β' t z : ℝ} (hβ : 0 ≤ β)
    (hβ'lo : β / 2 ≤ β') (hβ'hi : β' ≤ β)
    (ht : 0 ≤ t) (htmax : t ≤ 1 / 2) (hz : 0 ≤ z) (hzmax : z ≤ wilsonReserve / 64)
    (T P : Finset (Plaquette 4 n)) (p : Plaquette 4 n) :
    wilsonReserve / 8 * β ≤ referencePlaquetteWeight β β' t z T P p ∧
      referencePlaquetteWeight β β' t z T P p ≤ wilsonReserve * β := by
  have hw : (1 / 2 : ℝ) ≤ windingSourceWeight t T p ∧ windingSourceWeight t T p ≤ 1 := by
    unfold windingSourceWeight
    split_ifs <;> constructor <;> linarith
  have hb' : 0 ≤ β' := (by positivity : 0 ≤ β / 2).trans hβ'lo
  have hlow : β / 4 ≤ β' * windingSourceWeight t T p := by
    calc
      β / 4 = β / 2 * (1 / 2) := by ring
      _ ≤ _ := mul_le_mul hβ'lo hw.1 (by norm_num) hb'
  have hhigh : β' * windingSourceWeight t T p ≤ β :=
    (mul_le_mul_of_nonneg_left hw.2 hb').trans_eq (mul_one _) |>.trans hβ'hi
  have hlo := mul_le_mul_of_nonneg_right hlow wilsonReserve_pos.le
  have hhi := mul_le_mul_of_nonneg_right hhigh wilsonReserve_pos.le
  have hp := mul_le_mul_of_nonneg_right hzmax hβ
  have hbase := mul_nonneg wilsonReserve_pos.le hβ
  have htilt := mul_nonneg hz hβ
  unfold referencePlaquetteWeight
  split_ifs <;> constructor <;> linarith only [hlo, hhi, hp, hbase, htilt]

/-- The value of the two-source completed reference is exactly the sum
of reweighted primitive plaquette terms and reweighted winding squares. -/
theorem sourcedReferenceEnergy_eq_plaquetteSquares (j : ℕ) (β β' t z : ℝ)
    (T P : Finset (Plaquette 4 n)) (U : Field n) :
    β' * integerEnergy j univ U - t * β' * integerEnergy j T U -
          z * β * (2 * ∑ p ∈ P, plaquetteAction p U) =
      ∑ p : Plaquette 4 n, (referencePlaquetteWeight β β' t z T P p * plaquetteAction p U +
        β' * windingSourceWeight t T p / 2 *
          (‖integerRow j U p false‖ ^ 2 + ‖integerRow j U p true‖ ^ 2)) := by
  classical
  rw [show integerEnergy j T U =
      ∑ p : Plaquette 4 n, if p ∈ T then integerEnergyTerm j U p else 0 from by
    simp [integerEnergy]]
  rw [show (∑ p ∈ P, plaquetteAction p U) =
      ∑ p : Plaquette 4 n, if p ∈ P then plaquetteAction p U else 0 from by
    simp]
  simp only [integerEnergy, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  simp only [referencePlaquetteWeight, windingSourceWeight, integerEnergyTerm,
    plaquetteAction_apply]
  split_ifs <;> ring

/-- Erasing a winding row costs only a product of the original row norm
and the change norm in the lower bound. The square of the change has
the favorable sign. -/
theorem half_windingSquare_sub_bounds (x y : ℍ) :
    -‖y‖ * ‖x - y‖ ≤ (‖x‖ ^ 2 - ‖y‖ ^ 2) / 2 ∧
      (‖x‖ ^ 2 - ‖y‖ ^ 2) / 2 ≤ ‖y‖ * ‖x - y‖ + ‖x - y‖ ^ 2 / 2 := by
  have hx : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by
    rw [add_comm]
    simpa only [sub_add_cancel] using norm_add_le (x - y) y
  have hy : ‖y‖ - ‖x‖ ≤ ‖x - y‖ := by
    rw [norm_sub_rev]
    exact norm_sub_norm_le y x
  have hhigh := (sq_le_sq₀ (norm_nonneg x) (by positivity)).mpr hx
  refine ⟨?_, by nlinarith only [hhigh]⟩
  by_cases h : ‖y‖ ≤ ‖x‖
  · have hlo := (sq_le_sq₀ (norm_nonneg y) (norm_nonneg x)).mpr h
    nlinarith only [hlo, mul_nonneg (norm_nonneg y) (norm_nonneg (x - y))]
  · have hm := mul_le_mul_of_nonneg_right hy (norm_nonneg y)
    nlinarith only [hm, sq_nonneg (‖x‖ - ‖y‖)]

private theorem discountedShellMass_eq (m : ℕ → ℝ) (v : ℝ) (N : ℕ) :
    (∑ k ∈ range N, v ^ k * (m (k + 1) - m k)) =
      (1 - v) * (∑ k ∈ range N, v ^ k * (m (k + 1) - m 0)) +
        v ^ N * (m N - m 0) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, sum_range_succ, ih, pow_succ]
    ring

/-- Discounted exterior mass at a growing shell. The hypothesis bounds
cumulative masses; each individual increment may be large. -/
theorem discountedShellMass_le (m : ℕ → ℝ) (N : ℕ) {v growth : ℝ}
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hgrowth : 1 ≤ growth) (hdiscount : v * growth < 1)
    (h0 : 0 ≤ m 0) (hg : ∀ k, m k ≤ growth ^ k * m 0) :
    (∑ k ∈ range N, v ^ k * (m (k + 1) - m k)) ≤
      (growth - 1) / (1 - v * growth) * m 0 := by
  let M (k : ℕ) := growth ^ k * m 0
  have hM (k : ℕ) : m k - m 0 ≤ M k - M 0 := by
    simpa [M] using sub_le_sub_right (hg k) (m 0)
  have hgeom : (∑ k ∈ range N, (v * growth) ^ k) ≤ 1 / (1 - v * growth) := by
    apply (le_div_iff₀ (sub_pos.mpr hdiscount)).2
    rw [geom_sum_mul_neg]
    exact sub_le_self _ (pow_nonneg (mul_nonneg hv0 (by linarith only [hgrowth])) _)
  calc
    _ = _ := discountedShellMass_eq m v N
    _ ≤ (1 - v) * (∑ k ∈ range N, v ^ k * (M (k + 1) - M 0)) +
        v ^ N * (M N - M 0) :=
      add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum
        (fun k _ => mul_le_mul_of_nonneg_left (hM (k + 1)) (pow_nonneg hv0 _))) (sub_nonneg.mpr hv1))
        (mul_le_mul_of_nonneg_left (hM N) (pow_nonneg hv0 _))
    _ = ∑ k ∈ range N, v ^ k * (M (k + 1) - M k) := (discountedShellMass_eq M v N).symm
    _ = ((growth - 1) * m 0) * (∑ k ∈ range N, (v * growth) ^ k) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      simp only [M, pow_succ growth k, mul_pow]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hgeom
      (mul_nonneg (sub_nonneg.mpr hgrowth) h0)).trans_eq (by ring)

end CompletedReference

end Mettapedia.QuantumTheory.YangMills.WilsonRegionalReserveDebit
