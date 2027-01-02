/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonSecondGeneratedSources

/-!
# Joint selected sources at one Wilson kernel

A source on both adjacent lattices uses the union of the current
plaquettes and the backward coarse stencils. The forward kernel pays
the remaining selected mismatch source. For the second Wilson marginal
the combined estimate also retains its selected winding source.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open Finset MeasureTheory
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.WilsonAdjacentSource

open StrongCouplingCrossing (Plaquette Link support)
open WilsonDyadicGeometry (doubleIndex)
open SU2WilsonAveragedBlock (Field fineLaw coarseDensity coarseDensity_pos jointLaw jointLaw_probability)
open SU2WilsonAveragedCurvature (softGap)
open SU2WilsonAveragedFiniteEnergy (jointLaw_weighted_mismatch_source_le)
open SU2WilsonAssembly.ScaleTwo (plaquetteAction plaquetteAction_apply)
open WilsonAveragedSmallLarge (backwardPlaquettes card_backwardUnion_le card_supportUnion_le
  coarse_energy_selected_le energyWitnessCost energyWitnessCost_pos)
open WilsonKineticWinding (integerEnergy integerEnergy_nonneg)
open WilsonKineticResponse (sourceRate)
open WilsonSecondGeneratedSources (secondWilsonRate secondEntropy secondEntropy_pos
  integer_add_fractional_source)

/-- An adjacent-scale source with an arbitrary nonnegative current
insertion. Only the union of the selected backward stencils is charged
in the current law. -/
theorem joint_source_le (n : ℕ) {β σ : ℝ} (hβ : 0 ≤ β)
    (hσ : 0 ≤ σ) (hσmax : σ ≤ 1 / 512)
    (W : C(Field (doubleIndex n), ℝ)) (hW : ∀ U, 0 < W U)
    (G : C(Field (doubleIndex n), ℝ)) (hG : ∀ U, 0 ≤ G U)
    (P : Finset (Plaquette 4 (doubleIndex n))) (T : Finset (Plaquette 4 n)) :
    (∫ x, Real.exp (σ * β *
        ((∑ p ∈ P, plaquetteAction p x.2) + ∑ p ∈ T, plaquetteAction p x.1)) * G x.2
        ∂jointLaw n (4 * β) W) ≤
      Real.exp (16384 * σ * T.card) *
        (∫ U, Real.exp (((1 + energyWitnessCost) * σ) * β *
          (∑ p ∈ P ∪ T.biUnion backwardPlaquettes, plaquetteAction p U)) * G U
          ∂fineLaw n W) := by
  let B := P ∪ T.biUnion backwardPlaquettes
  let L := T.biUnion support
  let w : Link 4 n → ℝ := fun l => if l ∈ L then 256 * σ else 0
  let F : C(Field (doubleIndex n), ℝ) :=
    ⟨fun U => Real.exp (((1 + energyWitnessCost) * σ) * β *
      (∑ p ∈ B, plaquetteAction p U)) * G U, by fun_prop⟩
  have hw : ∀ l, 0 ≤ w l := fun l => by
    unfold w
    split_ifs <;> positivity
  have hwmax : ∀ l, w l ≤ 1 / 2 := fun l => by
    unfold w
    split_ifs <;> linarith only [hσmax]
  have hsw : (∑ l, w l) = 256 * σ * L.card := by
    simp only [w, sum_ite_mem_eq, sum_const, nsmul_eq_mul]
    ring
  have hgap (V : Field n) (U : Field (doubleIndex n)) :
      (4 * β) * ∑ l, w l * softGap V U l = σ * β * (1024 * ∑ l ∈ L, softGap V U l) := by
    simp only [w, ite_mul, zero_mul, sum_ite_mem_eq, ← mul_sum]
    ring
  have hae := jointLaw_weighted_mismatch_source_le n (by positivity : 0 ≤ 4 * β)
    W hW F (fun U => mul_nonneg (Real.exp_nonneg _) (hG U)) w hw hwmax
  let μ := jointLaw n (4 * β) W
  let _ : IsProbabilityMeasure μ := jointLaw_probability n (4 * β) W hW
  have hvalue (x : Field n × Field (doubleIndex n)) :
      Real.exp (σ * β *
        ((∑ p ∈ P, plaquetteAction p x.2) + ∑ p ∈ T, plaquetteAction p x.1)) * G x.2 ≤
        Real.exp ((4 * β) * ∑ l, w l * softGap x.1 x.2 l) * F x.2 := by
    have hpos (p : Plaquette 4 (doubleIndex n)) : 0 ≤ plaquetteAction p x.2 := by
      rw [plaquetteAction_apply]
      exact (SU2WilsonBlockIntegration.potential_bounds _).1
    have hcurrent : (∑ p ∈ P, plaquetteAction p x.2) ≤ ∑ p ∈ B, plaquetteAction p x.2 :=
      sum_le_sum_of_subset_of_nonneg subset_union_left (fun p _ _ => hpos p)
    have hread : (∑ p ∈ T.biUnion backwardPlaquettes, plaquetteAction p x.2)
        ≤ ∑ p ∈ B, plaquetteAction p x.2 :=
      sum_le_sum_of_subset_of_nonneg subset_union_right (fun p _ _ => hpos p)
    have hnext := coarse_energy_selected_le T x.1 x.2
    simp only [← plaquetteAction_apply] at hnext
    have hbudget : (∑ p ∈ P, plaquetteAction p x.2) + ∑ p ∈ T, plaquetteAction p x.1 ≤
        (1 + energyWitnessCost) * (∑ p ∈ B, plaquetteAction p x.2) +
          1024 * (∑ l ∈ L, softGap x.1 x.2 l) := by
      linarith only [hcurrent, hnext, mul_le_mul_of_nonneg_left hread energyWitnessCost_pos.le]
    simp only [F, ContinuousMap.coe_mk]
    rw [← mul_assoc, ← Real.exp_add, hgap]
    apply mul_le_mul_of_nonneg_right _ (hG x.2)
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left hbudget (mul_nonneg hσ hβ)
    linarith only [h]
  have hm := integral_mono (μ := μ) (f := fun x => Real.exp (σ * β *
      ((∑ p ∈ P, plaquetteAction p x.2) + ∑ p ∈ T, plaquetteAction p x.1)) * G x.2)
    (g := fun x => Real.exp ((4 * β) * ∑ l, w l * softGap x.1 x.2 l) * F x.2)
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun μ (by fun_prop))
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun μ (by unfold softGap; fun_prop))
    hvalue
  apply hm.trans (hae.trans ?_)
  have hL : (L.card : ℝ) ≤ 4 * T.card := by
    exact_mod_cast card_supportUnion_le T
  rw [hsw]
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg (fun U =>
    mul_nonneg (Real.exp_nonneg _) (hG U)))
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_left hL hσ]

attribute [local irreducible] WilsonKineticResponse.sourceRate in
/-- The actual two-step current density supports a mixed current and
next source, with the selected integer-path insertion retained. -/
theorem second_joint_source_le (n j : ℕ) {β β' t σ : ℝ}
    (hβ : 0 < β) (hβ' : 0 ≤ β') (hβle : β' ≤ β)
    (ht : 0 ≤ t) (htmax : t ≤ sourceRate) (hσ : 0 ≤ σ) (hσmax : σ ≤ 1 / 512)
    (hrate : (1 + energyWitnessCost) * σ ≤ secondWilsonRate / 2)
    (P T : Finset (Plaquette 4 (doubleIndex n))) (Q : Finset (Plaquette 4 n)) :
    let W := coarseDensity (doubleIndex n) (4 * β)
      (WilsonGeneratedSourceEntry.density (doubleIndex n) β (4 * β))
    (∫ x, Real.exp (t * β' * integerEnergy j T x.2 + σ * β *
        ((∑ p ∈ P, plaquetteAction p x.2) + ∑ p ∈ Q, plaquetteAction p x.1))
        ∂jointLaw n (4 * β) W) ≤
      Real.exp (16384 * σ * Q.card +
        (secondEntropy / 2) * ((T.card : ℝ) + P.card + 1028 * Q.card)) := by
  intro W
  let B := P ∪ Q.biUnion backwardPlaquettes
  let G : C(Field (doubleIndex n), ℝ) :=
    ⟨fun U => Real.exp (t * β' * integerEnergy j T U), by fun_prop⟩
  have hW (U : Field (doubleIndex n)) : 0 < W U := coarseDensity_pos _ _ _
    (WilsonGeneratedSourceEntry.density_pos _ _ _) _
  let _ : IsProbabilityMeasure (fineLaw n W) :=
    WilsonBlockElimination.isProbabilityMeasure_normalizedLaw volume W hW
  have h := joint_source_le n hβ.le hσ hσmax W hW G (fun _ => Real.exp_nonneg _) P Q
  have he (x : Field n × Field (doubleIndex n)) :
      Real.exp (σ * β * ((∑ p ∈ P, plaquetteAction p x.2) + ∑ p ∈ Q, plaquetteAction p x.1)) *
        G x.2 = Real.exp (t * β' * integerEnergy j T x.2 + σ * β *
          ((∑ p ∈ P, plaquetteAction p x.2) + ∑ p ∈ Q, plaquetteAction p x.1)) := by
    simp only [G, ContinuousMap.coe_mk, ← Real.exp_add, add_comm]
  simp_rw [he] at h
  apply h.trans
  let b : Plaquette 4 (doubleIndex n) → ℝ := fun p => if p ∈ B then 1 else 0
  have hb0 : ∀ p, 0 ≤ b p := fun p => by unfold b; split_ifs <;> norm_num
  have hb1 : ∀ p, b p ≤ 1 := fun p => by unfold b; split_ifs <;> norm_num
  have hsb : (∑ p, b p) = (B.card : ℝ) := by
    simp only [b, sum_ite_mem_eq, sum_const, nsmul_eq_mul, mul_one]
  have hsp (U : Field (doubleIndex n)) :
      (∑ p, b p * plaquetteAction p U) = ∑ p ∈ B, plaquetteAction p U := by
    simp only [b, ite_mul, one_mul, zero_mul, sum_ite_mem_eq]
  have hs := integer_add_fractional_source (doubleIndex n) j hβ
    (s := 4 * β) (u := 4 * β) le_rfl le_rfl T b hb0 hb1
  simp_rw [hsp] at hs
  rw [hsb] at hs
  have hI : (∫ U, Real.exp ((1 + energyWitnessCost) * σ * β *
        (∑ p ∈ B, plaquetteAction p U)) * G U ∂fineLaw n W) ≤
      Real.exp ((secondEntropy / 2) * ((T.card : ℝ) + B.card)) := by
    refine (integral_mono
      (g := fun U => Real.exp (2 * sourceRate * β * integerEnergy j T U +
        (secondWilsonRate / 2) * β * ∑ p ∈ B, plaquetteAction p U))
      (CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by fun_prop))
      (CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by fun_prop)) ?_).trans hs
    intro U
    have hsum : 0 ≤ ∑ p ∈ B, plaquetteAction p U := sum_nonneg (fun p _ => by
      rw [plaquetteAction_apply]
      exact (SU2WilsonBlockIntegration.potential_bounds _).1)
    have htβ : t * β' ≤ 2 * sourceRate * β := by
      have hr := ht.trans htmax
      have h := mul_le_mul htmax hβle hβ' hr
      linarith only [h, mul_nonneg hr hβ.le]
    simp only [G, ContinuousMap.coe_mk, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right htβ (integerEnergy_nonneg j T U),
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrate hβ.le) hsum]
  refine (mul_le_mul_of_nonneg_left hI (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hB : (B.card : ℝ) ≤ P.card + 1028 * Q.card := by
    exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_left (card_backwardUnion_le Q) _)
  have hb := mul_le_mul_of_nonneg_left hB (div_nonneg secondEntropy_pos.le (by norm_num : (0 : ℝ) ≤ 2))
  linarith only [hb]

end Mettapedia.QuantumTheory.YangMills.WilsonAdjacentSource
