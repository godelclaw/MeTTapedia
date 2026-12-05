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
  have hp := prod_le_prod (s := M) (fun x _ => (cellBad_bounds θ x U).1) (fun x _ => h x)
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
open SU2WilsonAveragedLaplace (History historyCost historyCost_bounds)
open SU2WilsonAveragedStability (localHistoryCoercivity localHistoryCoercivity_pos
  historyAction_extensive_lower)
open SU2WilsonAssembly.ScaleTwo (totalAction totalAction_apply totalAction_nonneg)
open WilsonAveragedSmallLarge (energyWitnessCost energyWitnessCost_pos coarse_energy_selected_le)
open WilsonKineticWinding (integerEnergy integerEnergy_mono integerEnergy_upper integerEnergy_nonneg)
open WilsonKineticWindingSources (integerEnergyUpper_le)
open WilsonKineticResponse (sourceRate sourceRate_mul_upper energyUpper)

def adjacentEnergyRate : ℝ :=
  min (localHistoryCoercivity 4 / (2 * (1 + energyWitnessCost))) (1 / 256)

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
  have he : integerEnergy j T U ≤ energyUpper * S :=
    (integerEnergy_mono j (subset_univ T) U).trans ((integerEnergy_upper j U).trans
      (mul_le_mul_of_nonneg_right integerEnergyUpper_le hS))
  have hs : t * β' * integerEnergy j T U ≤ β * (localHistoryCoercivity 4 / 16 * S) := by
    have hrate : 0 ≤ sourceRate := ht.trans htmax
    have hprod : t * β' ≤ sourceRate * β :=
      mul_le_mul htmax hβ hβ'.ge hrate
    calc
      _ ≤ (sourceRate * β) * (energyUpper * S) :=
        mul_le_mul hprod he (integerEnergy_nonneg j T U) (mul_nonneg hrate hb)
      _ = β * ((sourceRate * energyUpper) * S) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right sourceRate_mul_upper hS) hb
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

end Mettapedia.QuantumTheory.YangMills.WilsonRegionalReserveDebit
