/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonGeneratedSourceEntry
import Mettapedia.QuantumTheory.YangMills.WilsonKineticCalibration

/-!
# Sources under the second generated Wilson law

Two exact normalized kernel steps retain a selected Wilson source. The
fixed reference calibration still fits its rate, including for the
integer-path source. Fractional Wilson weights keep their total entropy.
-/

noncomputable section
set_option autoImplicit false

open Finset MeasureTheory
open scoped Topology Quaternion

namespace Mettapedia.QuantumTheory.YangMills.WilsonSecondGeneratedSources

open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonAveragedBlock
open WilsonGeneratedSourceEntry (density density_pos entropy entropy_pos wilsonRate)
open WilsonKineticResponse (energyUpper energyUpper_pos sourceRate sourceRate_mul_upper)
open WilsonAveragedSmallLarge (energyWitnessCost energyWitnessCost_pos)
open SU2WilsonAssembly.ScaleTwo (plaquetteAction plaquetteAction_apply)
open WilsonBlockElimination

def secondWilsonRate : ℝ := wilsonRate / energyWitnessCost

def secondEntropy : ℝ := 1028 * entropy + 32

lemma secondWilsonRate_pos : 0 < secondWilsonRate := by
  unfold secondWilsonRate wilsonRate
  exact div_pos (div_pos SU2WilsonAssembly.ScaleTwo.TreeGauge.jointSourceScale_pos
    energyWitnessCost_pos) energyWitnessCost_pos

lemma secondEntropy_pos : 0 < secondEntropy := by
  unfold secondEntropy
  positivity [entropy_pos]

theorem source_rate_budget : sourceRate * energyUpper ≤ secondWilsonRate / 4 := by
  apply sourceRate_mul_upper.trans
  apply (div_le_div_of_nonneg_right WilsonKineticCalibration.localHistoryCoercivity_upper
    (by norm_num : (0 : ℝ) ≤ 16)).trans
  norm_num [secondWilsonRate, wilsonRate, energyWitnessCost,
    SU2WilsonAssembly.ScaleTwo.TreeGauge.jointSourceScale,
    SU2WilsonAssembly.ScaleTwo.TreeGauge.thermalSourceScale]

/-- The selected source uses the actual second stochastic marginal of Wilson data. -/
theorem wilson_source (n : ℕ) {β s u : ℝ} (hβ : 0 < β) (hs : 4 * β ≤ s)
    (hu : 4 * β ≤ u) (T : Finset (Plaquette 4 n)) :
    (∫ V, Real.exp (secondWilsonRate * β * ∑ p ∈ T, plaquetteAction p V)
      ∂coarseLaw n u (density n β s)) ≤ Real.exp (secondEntropy * T.card) := by
  have h0 : 0 ≤ wilsonRate := by
    unfold wilsonRate
    exact div_nonneg SU2WilsonAssembly.ScaleTwo.TreeGauge.jointSourceScale_pos.le
      energyWitnessCost_pos.le
  have h1 : wilsonRate ≤ 1 := by
    norm_num [wilsonRate, energyWitnessCost,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.jointSourceScale,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.thermalSourceScale]
  have h := WilsonAveragedSmallLarge.coarse_energy_source_le n hβ hu h0 h1 entropy_pos.le
    (density n β s) (density_pos n β s) (fun S => by
      have hS := WilsonGeneratedSourceEntry.wilson_source n hβ hs S
      have he : wilsonRate / 2 * (2 * β) = wilsonRate * β := by ring
      simpa only [he, plaquetteAction_apply] using hS) T
  simpa only [secondWilsonRate, secondEntropy, plaquetteAction_apply] using h

/-- The actual second generated law pays the completed integer-path source
at four times the fixed reference rate. -/
theorem integer_source (n j : ℕ) {β s u : ℝ} (hβ : 0 < β) (hs : 4 * β ≤ s)
    (hu : 4 * β ≤ u) (T : Finset (Plaquette 4 n)) :
    (∫ V, Real.exp ((4 * sourceRate) * β * WilsonKineticWinding.integerEnergy j T V)
      ∂coarseLaw n u (density n β s)) ≤ Real.exp (secondEntropy * T.card) := by
  let μ := coarseLaw n u (density n β s)
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_normalizedLaw volume _
    (coarseDensity_pos _ _ _ (density_pos n β s))
  have h := WilsonKineticWindingSources.reference_source_of_wilson_sources n j μ
    (u := secondWilsonRate / 4) (by positivity : 0 ≤ 4 * β) secondEntropy_pos.le
    source_rate_budget (fun S => by
      have he : secondWilsonRate / 4 * (4 * β) = secondWilsonRate * β := by ring
      simpa only [he] using wilson_source n hβ hs hu S) T
  have he : sourceRate * (4 * β) = (4 * sourceRate) * β := by ring
  simpa only [μ, he] using h

/-- Fractional physical Wilson sources retain the actual normalized
second law and pay entropy in proportion to their total weight. -/
theorem fractional_wilson_source (n : ℕ) {β s u : ℝ} (hβ : 0 < β)
    (hs : 4 * β ≤ s) (hu : 4 * β ≤ u) (w : Plaquette 4 n → ℝ)
    (hw0 : ∀ p, 0 ≤ w p) (hw1 : ∀ p, w p ≤ 1) :
    (∫ V, Real.exp (secondWilsonRate * β * ∑ p, w p * plaquetteAction p V)
      ∂coarseLaw n u (density n β s)) ≤ Real.exp (secondEntropy * ∑ p, w p) := by
  let μ := coarseLaw n u (density n β s)
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_normalizedLaw volume _
    (coarseDensity_pos _ _ _ (density_pos n β s))
  have h := Mettapedia.ProbabilityTheory.FiniteExponentialSources.fractional_source μ
    univ (fun p V => secondWilsonRate * β * plaquetteAction p V) (fun _ => secondEntropy) w
    (by intro p; fun_prop) hw0 hw1
    (fun T _ => CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by fun_prop))
    (fun T _ => by
      simpa only [← mul_sum, sum_const, nsmul_eq_mul, mul_comm] using wilson_source n hβ hs hu T)
  have he (V : Field n) :
      (∑ p, w p * (secondWilsonRate * β * plaquetteAction p V)) =
        secondWilsonRate * β * ∑ p, w p * plaquetteAction p V := by
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    ring
  have hf : (∑ p, w p * secondEntropy) = secondEntropy * ∑ p, w p := by
    rw [mul_sum]
    exact sum_congr rfl (fun p _ => mul_comm _ _)
  simpa only [μ, he, hf] using h.2

attribute [local irreducible] WilsonKineticResponse.sourceRate in
/-- The retained integer-path insertion and a fractional physical source
share the same second-law budget, even on overlapping plaquettes. -/
theorem integer_add_fractional_source (n j : ℕ) {β s u : ℝ} (hβ : 0 < β)
    (hs : 4 * β ≤ s) (hu : 4 * β ≤ u) (T : Finset (Plaquette 4 n))
    (w : Plaquette 4 n → ℝ) (hw0 : ∀ p, 0 ≤ w p) (hw1 : ∀ p, w p ≤ 1) :
    (∫ V, Real.exp ((2 * sourceRate) * β * WilsonKineticWinding.integerEnergy j T V +
        (secondWilsonRate / 2) * β * ∑ p, w p * plaquetteAction p V)
      ∂coarseLaw n u (density n β s)) ≤ Real.exp ((secondEntropy / 2) * (T.card + ∑ p, w p)) := by
  let b := WilsonKineticWindingSources.fractionalLoad T
  let v := fun p => (b p + w p) / 2
  have hb (p : Plaquette 4 n) : 0 ≤ b p ∧ b p ≤ 1 :=
    WilsonKineticWindingSources.fractionalLoad_bounds T p
  have hv0 (p : Plaquette 4 n) : 0 ≤ v p := div_nonneg (add_nonneg (hb p).1 (hw0 p)) (by norm_num)
  have hv1 (p : Plaquette 4 n) : v p ≤ 1 := by
    dsimp only [v]
    linarith only [(hb p).2, hw1 p]
  let μ := coarseLaw n u (density n β s)
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_normalizedLaw volume _
    (coarseDensity_pos _ _ _ (density_pos n β s))
  have hcoeff : (2 * sourceRate) * energyUpper ≤ secondWilsonRate / 2 := by
    linarith only [source_rate_budget]
  have hsum : (∑ p, v p) = ((∑ p, b p) + ∑ p, w p) / 2 := by
    simp only [v, ← sum_div, sum_add_distrib]
  have hpoint (V : Field n) :
      (2 * sourceRate) * β * WilsonKineticWinding.integerEnergy j T V +
        (secondWilsonRate / 2) * β * (∑ p, w p * plaquetteAction p V) ≤
      secondWilsonRate * β * ∑ p, v p * plaquetteAction p V := by
    have hnonneg : 0 ≤ ∑ p, b p * plaquetteAction p V := by
      apply sum_nonneg
      intro p _
      exact mul_nonneg (hb p).1 (by
        simpa only [plaquetteAction_apply] using
          (SU2WilsonBlockIntegration.potential_bounds (holonomy (fun i => V (linkAt p i)))).1)
    have he : (∑ p, WilsonKineticWindingSources.sourceLoad T p * plaquetteAction p V) =
        energyUpper * ∑ p, b p * plaquetteAction p V := by
      rw [mul_sum]
      apply sum_congr rfl
      intro p _
      dsimp only [b, WilsonKineticWindingSources.fractionalLoad]
      field_simp [energyUpper_pos.ne']
    have hE := mul_le_mul_of_nonneg_left
      ((WilsonKineticWindingSources.energy_le_sourceLoad j T V).trans_eq he)
      (by positivity [WilsonKineticResponse.sourceRate_pos] : 0 ≤ (2 * sourceRate) * β)
    have hC := mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hβ.le hnonneg)
    have ht : (∑ p, v p * plaquetteAction p V) =
        ((∑ p, b p * plaquetteAction p V) + ∑ p, w p * plaquetteAction p V) / 2 := by
      simp only [v, div_mul_eq_mul_div, ← sum_div, add_mul, sum_add_distrib]
    rw [ht]
    nlinarith only [hE, hC]
  apply (integral_mono (CompactTransferGap.IntegralKernel.integrable_continuous_fun μ (by fun_prop))
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun μ (by fun_prop))
    (fun V => Real.exp_le_exp.mpr (hpoint V))).trans
  apply (fractional_wilson_source n hβ hs hu v hv0 hv1).trans
  rw [hsum]
  apply Real.exp_le_exp.mpr
  have hmass : (∑ p, b p) ≤ (T.card : ℝ) := WilsonKineticWindingSources.fractionalLoad_sum_le T
  nlinarith only [mul_le_mul_of_nonneg_left hmass secondEntropy_pos.le]

open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates (quaternion)

/-- At the physical cutoff threshold, either the center plaquette
exceeds a quarter of the thermal radius or one of its four links
exceeds a sixteenth of that radius relative to the center. -/
theorem plaquette_bad_has_center_or_link (u w : Fin 4 → SU2) {θ : ℝ}
    (hbad : θ / 2 < ‖quaternion (holonomy u) - 1‖) :
    θ / 4 < ‖quaternion (holonomy w) - 1‖ ∨
      ∃ i : Fin 4, θ / 16 < ‖quaternion (u i) - quaternion (w i)‖ := by
  by_contra h
  push Not at h
  apply (not_le_of_gt hbad)
  have hd := SU2WilsonAveragedFiniteEnergy.norm_holonomy_difference_le u w
  have hl : (∑ i : Fin 4, ‖quaternion (u i) - quaternion (w i)‖) ≤
      ∑ _ : Fin 4, θ / 16 :=
    sum_le_sum (fun i _ => h.2 i)
  norm_num [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul] at hl
  have ht : ‖quaternion (holonomy u) - 1‖ ≤
      ‖quaternion (holonomy u) - quaternion (holonomy w)‖ + ‖quaternion (holonomy w) - 1‖ := by
    rw [← sub_add_sub_cancel (quaternion (holonomy u)) (quaternion (holonomy w)) (1 : ℍ)]
    exact norm_add_le _ _
  linarith only [ht, hd, hl, h.1]

end Mettapedia.QuantumTheory.YangMills.WilsonSecondGeneratedSources
