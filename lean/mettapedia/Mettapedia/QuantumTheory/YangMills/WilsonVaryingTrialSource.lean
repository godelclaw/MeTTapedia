/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonRegionalReserveDebit
import Mettapedia.QuantumTheory.YangMills.WilsonSecondGeneratedSources

/-!
# Varying-trial cutoff prices for the second generated Wilson law

The trial field may vary with the retained field and fluctuating collar.
A comparison of the uncut denominators converts the selected Wilson
moment into a price for the original cutoff under the actual outgoing law.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

open Finset MeasureTheory
open scoped Classical Topology

namespace Mettapedia.QuantumTheory.YangMills.WilsonVaryingTrialSource

open StrongCouplingCrossing (Site Plane Link Plaquette support)
open WilsonDyadicGeometry (doubleIndex)
open SU2WilsonAveragedBlock (Field coarseDensity coarseDensity_pos coarseLaw fineLaw
  coarseLaw_probability conditionalLaw integral_conditionalLaw project expectation_project)
open WilsonBlockElimination (expectation partition_pos integral_normalizedLaw marginal marginal_pos)
open WilsonPhysicalWindowCompensation (cellPlaquettes cellBad cellBad_bounds faceChord centerCurvature)
open WilsonRegionalReserveDebit (markedCurvature prod_cellBad_le_tilt)
open SU2WilsonAssembly.ScaleTwo (plaquetteAction plaquetteAction_apply)
open WilsonKineticWinding (integerEnergy integerEnergy_nonneg)
open WilsonKineticResponse (sourceRate)
open WilsonSecondGeneratedSources (secondEntropy secondWilsonRate integer_add_fractional_source)
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)

private def secondPrior (n : ℕ) (β : ℝ) : C(Field (doubleIndex n), ℝ) :=
  coarseDensity (doubleIndex n) (4 * β)
    (WilsonGeneratedSourceEntry.density (doubleIndex n) β (4 * β))

private theorem secondPrior_pos (n : ℕ) (β : ℝ) (U : Field (doubleIndex n)) :
    0 < secondPrior n β U :=
  coarseDensity_pos _ _ _ (WilsonGeneratedSourceEntry.density_pos _ _ _) U

private def windingWeight {n : ℕ} (j : ℕ) (β' t : ℝ) (T : Finset (Plaquette 4 n)) :
    C(Field n, ℝ) :=
  ⟨fun U => Real.exp (t * β' * integerEnergy j T U), by fun_prop⟩

/-- The actual second marginal with its explicit selected winding insertion. -/
def tiltedPrior (n j : ℕ) (β β' t : ℝ) (T : Finset (Plaquette 4 (doubleIndex n))) :
    C(Field (doubleIndex n), ℝ) :=
  secondPrior n β * windingWeight j β' t T

theorem tiltedPrior_pos (n j : ℕ) (β β' t : ℝ) (T : Finset (Plaquette 4 (doubleIndex n)))
    (U : Field (doubleIndex n)) : 0 < tiltedPrior n j β β' t T U :=
  mul_pos (secondPrior_pos n β U) (Real.exp_pos _)

/-- Links on the six plaquettes of the marked cells, with shared links counted once. -/
def markedLinks {n : ℕ} (M : Finset (Site 4 (doubleIndex n))) : Finset (Link 4 (doubleIndex n)) :=
  (M ×ˢ (univ : Finset (Plane 4))).biUnion support

theorem card_markedLinks_le {n : ℕ} (M : Finset (Site 4 (doubleIndex n))) :
    (markedLinks M).card ≤ 24 * M.card := by
  have h := WilsonAveragedSmallLarge.card_supportUnion_le
    (M ×ˢ (univ : Finset (Plane 4)))
  simp only [card_product, card_univ, show Fintype.card (Plane 4) = 6 by decide] at h
  calc
    (markedLinks M).card ≤ 4 * (M.card * 6) := h
    _ = 24 * M.card := by ring

/-- Reset the marked links to the aligned lift in the cell-rooted gauge.
All other rooted coordinates retain their input values. -/
def resetMarkedLinks {n : ℕ} (M : Finset (Site 4 (doubleIndex n))) :
    C(Field n × Field (doubleIndex n), Field (doubleIndex n)) :=
  ⟨fun p l => if l ∈ markedLinks M then WilsonBlockGauge.referenceLift p.1 l
    else WilsonBlockGauge.gaugeFix p.2 l, by
    apply continuous_pi
    intro l
    split_ifs
    · unfold WilsonBlockGauge.referenceLift
      split_ifs <;> fun_prop
    · exact (continuous_apply l).comp (WilsonBlockGauge.continuous_gaugeFix.comp continuous_snd)⟩

/-- The whole reference partition with a trial that may vary over the
integration variables. The outgoing kernel and winding insertion are
evaluated at the integrated field. -/
def matchedWeight (n j : ℕ) (β β' t : ℝ) (T : Finset (Plaquette 4 (doubleIndex n)))
    (trial : C(Field n × Field (doubleIndex n), Field (doubleIndex n))) :
    C(Field n × Field (doubleIndex n), ℝ) :=
  ⟨fun p => secondPrior n β (trial p) *
    Real.exp (β' * (integerEnergy 1 univ (trial p) - integerEnergy 1 univ p.2)) *
    windingWeight j β' t T p.2 * SU2WilsonAveragedBlock.density n (4 * β) p, by fun_prop⟩

theorem matchedWeight_pos (n j : ℕ) (β β' t : ℝ) (T : Finset (Plaquette 4 (doubleIndex n)))
    (trial : C(Field n × Field (doubleIndex n), Field (doubleIndex n)))
    (p : Field n × Field (doubleIndex n)) : 0 < matchedWeight n j β β' t T trial p :=
  mul_pos (mul_pos (mul_pos (secondPrior_pos n β (trial p)) (Real.exp_pos _))
    (Real.exp_pos _)) (SU2WilsonAveragedBlock.density_pos _ _ _)

/-- The product of the original physical bad factors. -/
def physicalCutoff {n : ℕ} (θ : ℝ) (M : Finset (Site 4 (doubleIndex n))) :
    C(Field (doubleIndex n), ℝ) :=
  ⟨fun U => ∏ x ∈ M, cellBad θ x U, by
    apply continuous_finsetProd
    intro x _
    unfold cellBad
    fun_prop⟩

private theorem physicalCutoff_nonneg {n : ℕ} (θ : ℝ) (M : Finset (Site 4 (doubleIndex n)))
    (U : Field (doubleIndex n)) : 0 ≤ physicalCutoff θ M U :=
  prod_nonneg (fun x _ => (cellBad_bounds θ x U).1)

private theorem markedCurvature_eq {n : ℕ} (M : Finset (Site 4 (doubleIndex n)))
    (U : Field (doubleIndex n)) :
    markedCurvature M U = 2 * ∑ p ∈ M ×ˢ (univ : Finset (Plane 4)), plaquetteAction p U := by
  rw [markedCurvature, sum_product, mul_sum]
  apply sum_congr rfl
  intro x _
  have hcell : cellPlaquettes x = ({x} : Finset (Site 4 (doubleIndex n))) ×ˢ univ := by
    ext p
    simp only [cellPlaquettes, mem_filter, mem_univ, true_and, mem_product, mem_singleton, and_true]
  rw [centerCurvature, hcell, sum_product, sum_singleton, mul_sum]
  apply sum_congr rfl
  intro q _
  rw [faceChord, SU2WilsonCoordinates.norm_quaternion_sub_one_sq, plaquetteAction_apply]

private theorem fine_cutoff_le (n j : ℕ) {β β' t θ v : ℝ}
    (hβ : 0 < β) (hβ' : 0 ≤ β') (hβle : β' ≤ β) (ht : 0 ≤ t) (htmax : t ≤ sourceRate)
    (hθ : 0 < θ) (hv : 0 ≤ v) (hvmax : 2 * v ≤ secondWilsonRate / 2)
    (M : Finset (Site 4 (doubleIndex n))) (T : Finset (Plaquette 4 (doubleIndex n))) :
    (∫ U, physicalCutoff θ M U ∂fineLaw n (tiltedPrior n j β β' t T)) ≤
      Real.exp (-(v * β * (θ / 2) ^ 2 * M.card) +
        (secondEntropy / 2) * ((T.card : ℝ) + 6 * M.card)) := by
  let P := M ×ˢ (univ : Finset (Plane 4))
  let w : Plaquette 4 (doubleIndex n) → ℝ := fun p => if p ∈ P then 1 else 0
  let G := windingWeight j β' t T
  let B := physicalCutoff θ M
  let W := secondPrior n β
  have hG (U : Field (doubleIndex n)) : 1 ≤ G U :=
    Real.one_le_exp (mul_nonneg (mul_nonneg ht hβ') (integerEnergy_nonneg j T U))
  have hw0 (p : Plaquette 4 (doubleIndex n)) : 0 ≤ w p := by unfold w; split_ifs <;> norm_num
  have hw1 (p : Plaquette 4 (doubleIndex n)) : w p ≤ 1 := by unfold w; split_ifs <;> norm_num
  have hsum (U : Field (doubleIndex n)) :
      (∑ p, w p * plaquetteAction p U) = ∑ p ∈ P, plaquetteAction p U := by
    simp only [w, ite_mul, one_mul, zero_mul, sum_ite_mem_eq]
  have hw : (∑ p, w p) = (6 : ℝ) * M.card := by
    simp only [w, sum_ite_mem_eq, sum_const, nsmul_eq_mul, mul_one, P, card_product,
      card_univ, show Fintype.card (Plane 4) = 6 by decide, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hmoment := integer_add_fractional_source (doubleIndex n) j hβ
    (s := 4 * β) (u := 4 * β) le_rfl le_rfl T w hw0 hw1
  simp_rw [hsum] at hmoment
  rw [hw] at hmoment
  let F : C(Field (doubleIndex n), ℝ) := ⟨fun U => Real.exp ((2 * sourceRate) * β *
    integerEnergy j T U + (secondWilsonRate / 2) * β * ∑ p ∈ P, plaquetteAction p U), by fun_prop⟩
  let μ := fineLaw n W
  let _ : IsProbabilityMeasure μ := WilsonBlockElimination.isProbabilityMeasure_normalizedLaw
    volume W (secondPrior_pos n β)
  have hmoment' : (∫ U, F U ∂μ) ≤ _ := hmoment
  let k := -(v * β * (θ / 2) ^ 2 * (M.card : ℝ))
  have hpoint (U : Field (doubleIndex n)) : G U * B U ≤ Real.exp k * F U := by
    have hcut := prod_cellBad_le_tilt hθ (mul_nonneg hv hβ.le) M U
    rw [markedCurvature_eq] at hcut
    have hkin : 0 ≤ ∑ p ∈ P, plaquetteAction p U := sum_nonneg (fun p _ => by
      rw [plaquetteAction_apply]
      exact (SU2WilsonBlockIntegration.potential_bounds _).1)
    have htβ : t * β' ≤ (2 * sourceRate) * β := by
      have h := mul_le_mul htmax hβle hβ' (ht.trans htmax)
      linarith only [h, mul_nonneg (ht.trans htmax) hβ.le]
    change G U * (∏ x ∈ M, cellBad θ x U) ≤ _
    refine (mul_le_mul_of_nonneg_left hcut ((hG U).trans' zero_le_one)).trans ?_
    simp only [G, windingWeight, F, ContinuousMap.coe_mk, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp only [k, P] at *
    have hvβ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hvmax hβ.le) hkin
    have he := mul_le_mul_of_nonneg_right htβ (integerEnergy_nonneg j T U)
    nlinarith only [hvβ, he]
  have hZ : (∫ U, W U) ≤ ∫ U, W U * G U := by
    refine integral_mono (integrable_continuous_fun volume W.continuous)
      (integrable_continuous_fun volume (W.continuous.mul G.continuous)) (fun U => ?_)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hG U) (secondPrior_pos n β U).le
  have htransfer : (∫ U, B U ∂fineLaw n (tiltedPrior n j β β' t T)) ≤
      ∫ U, (G * B) U ∂μ := by
    change (∫ U, B U ∂WilsonBlockElimination.normalizedLaw volume (W * G)) ≤
      ∫ U, (G * B) U ∂WilsonBlockElimination.normalizedLaw volume W
    have hWG : ∀ U, 0 < (W * G) U := tiltedPrior_pos n j β β' t T
    have hW : ∀ U, 0 < W U := secondPrior_pos n β
    rw [integral_normalizedLaw volume (W * G) hWG B,
      integral_normalizedLaw volume W hW (G * B)]
    simp only [expectation, ContinuousMap.mul_apply, mul_assoc]
    apply div_le_div_of_nonneg_left _ (partition_pos volume W (secondPrior_pos n β)) hZ
    exact integral_nonneg (fun U => mul_nonneg (secondPrior_pos n β U).le
      (mul_nonneg ((hG U).trans' zero_le_one) (physicalCutoff_nonneg θ M U)))
  refine htransfer.trans ((integral_mono (integrable_continuous_fun μ (G * B).continuous)
    (integrable_continuous_fun μ (F.continuous.const_mul _)) hpoint).trans ?_)
  rw [integral_const_mul, Real.exp_add]
  exact mul_le_mul_of_nonneg_left hmoment' (Real.exp_nonneg _)

/-- The original physical cutoff under the actual outgoing Wilson law,
with the varying-trial normalization kept in the averaged observable.
The hypothesis prices the complete uncut denominator on the retained guard. -/
theorem averaged_varying_trial_cutoff_le (n j : ℕ) {β β' t θ v δ : ℝ}
    (hβ : 0 < β) (hβ' : 0 ≤ β') (hβle : β' ≤ β) (ht : 0 ≤ t) (htmax : t ≤ sourceRate)
    (hθ : 0 < θ) (hv : 0 ≤ v) (hvmax : 2 * v ≤ secondWilsonRate / 2)
    (M : Finset (Site 4 (doubleIndex n))) (T : Finset (Plaquette 4 (doubleIndex n)))
    (trial : C(Field n × Field (doubleIndex n), Field (doubleIndex n)))
    (guard : Set (Field n)) (hguard : MeasurableSet guard) :
    let W := tiltedPrior n j β β' t T
    let Z := coarseDensity n (4 * β) W
    let Zstar := marginal volume (matchedWeight n j β β' t T trial)
    let P := project n (4 * β) W (tiltedPrior_pos n j β β' t T) (physicalCutoff θ M)
    (∀ V ∈ guard, Z V ≤ Real.exp (δ * M.card) * Zstar V) →
      (∫ V in guard, Z V / Zstar V * P V ∂coarseLaw n (4 * β) W) ≤
        Real.exp ((δ - v * β * (θ / 2) ^ 2) * M.card +
          (secondEntropy / 2) * ((T.card : ℝ) + 6 * M.card)) := by
  intro W Z Zstar P hcomp
  have hW := tiltedPrior_pos n j β β' t T
  have hZ := coarseDensity_pos n (4 * β) W hW
  have hZstar := marginal_pos volume _ (matchedWeight_pos n j β β' t T trial)
  have hP (V : Field n) : 0 ≤ P V := by
    dsimp only [P]
    rw [← integral_conditionalLaw n (4 * β) W hW (physicalCutoff θ M) V]
    exact integral_nonneg (physicalCutoff_nonneg θ M)
  let ν := coarseLaw n (4 * β) W
  let _ : IsProbabilityMeasure ν := coarseLaw_probability n (4 * β) W hW
  have hI := integrable_continuous_fun ν
    ((Z.continuous.div Zstar.continuous (fun V => (hZstar V).ne')).mul P.continuous)
  have hJ := integrable_continuous_fun ν (P.continuous.const_mul (Real.exp (δ * M.card)))
  have hle := setIntegral_mono_on hI.integrableOn hJ.integrableOn hguard (fun V hV =>
    mul_le_mul_of_nonneg_right ((div_le_iff₀ (hZstar V)).mpr (hcomp V hV)) (hP V))
  refine hle.trans ((setIntegral_le_integral hJ (Filter.Eventually.of_forall (fun V =>
    mul_nonneg (Real.exp_nonneg _) (hP V)))).trans ?_)
  have hPint : (∫ V, P V ∂ν) = ∫ U, physicalCutoff θ M U ∂fineLaw n W := by
    change (∫ V, P V ∂WilsonBlockElimination.normalizedLaw volume Z) =
      ∫ U, physicalCutoff θ M U ∂WilsonBlockElimination.normalizedLaw volume W
    rw [integral_normalizedLaw volume Z hZ P,
      integral_normalizedLaw volume W hW (physicalCutoff θ M)]
    exact expectation_project n (4 * β) W hW _
  rw [integral_const_mul, hPint]
  refine (mul_le_mul_of_nonneg_left
    (fine_cutoff_le n j hβ hβ' hβle ht htmax hθ hv hvmax M T) (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  ring_nf
  rfl

/-- At the thermal radius half the physical price remains once the
denominator comparison and the six face entropies fit the other half. -/
theorem averaged_thermal_cutoff_le (n j : ℕ) {β β' t p v δ : ℝ}
    (hβ : 0 < β) (hβ' : 0 ≤ β') (hβle : β' ≤ β) (ht : 0 ≤ t) (htmax : t ≤ sourceRate)
    (hp : 0 < p) (hv : 0 ≤ v) (hvmax : 2 * v ≤ secondWilsonRate / 2)
    (hspend : δ + 3 * secondEntropy ≤ v * p ^ 2 / 8)
    (M : Finset (Site 4 (doubleIndex n))) (T : Finset (Plaquette 4 (doubleIndex n)))
    (guard : Set (Field n)) (hguard : MeasurableSet guard) :
    let trial := resetMarkedLinks M
    let W := tiltedPrior n j β β' t T
    let Z := coarseDensity n (4 * β) W
    let Zstar := marginal volume (matchedWeight n j β β' t T trial)
    let P := project n (4 * β) W (tiltedPrior_pos n j β β' t T)
      (physicalCutoff (p / Real.sqrt β) M)
    (∀ V ∈ guard, Z V ≤ Real.exp (δ * M.card) * Zstar V) →
      (∫ V in guard, Z V / Zstar V * P V ∂coarseLaw n (4 * β) W) ≤
        Real.exp (-(v * p ^ 2 / 8) * M.card + (secondEntropy / 2) * T.card) := by
  intro trial W Z Zstar P hcomp
  have hθ := div_pos hp (Real.sqrt_pos.2 hβ)
  have h := averaged_varying_trial_cutoff_le n j hβ hβ' hβle ht htmax hθ hv hvmax
    M T trial guard hguard hcomp
  refine h.trans (Real.exp_le_exp.mpr ?_)
  have hscale : v * β * (p / Real.sqrt β / 2) ^ 2 = v * p ^ 2 / 4 := by
    rw [div_pow, div_pow, Real.sq_sqrt hβ.le]
    field_simp [hβ.ne']
    ring
  rw [hscale]
  nlinarith only [mul_le_mul_of_nonneg_right hspend (show 0 ≤ (M.card : ℝ) by positivity)]

end Mettapedia.QuantumTheory.YangMills.WilsonVaryingTrialSource
