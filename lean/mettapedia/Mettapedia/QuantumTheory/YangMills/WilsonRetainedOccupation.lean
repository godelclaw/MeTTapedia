/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonSecondGeneratedSources

/-!
# Occupation bounds with retained curvature

A conditional probability with a local retained-curvature debit also has
the bound one. Interpolating the two bounds lets the actual retained
Wilson source pay the debit at a smaller rate. The instances use the
first, second and third normalized averaged Wilson marginals.
-/

noncomputable section
set_option autoImplicit false

open Finset MeasureTheory

namespace Mettapedia.QuantumTheory.YangMills.WilsonRetainedOccupation

open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonAveragedBlock
open WilsonBlockElimination
open WilsonAveragedSmallLarge (energyWitnessCost energyWitnessCost_pos)
open SU2WilsonAssembly.ScaleTwo (plaquetteAction plaquetteAction_apply)
open WilsonGeneratedSourceEntry (density density_pos wilsonRate entropy)
open WilsonSecondGeneratedSources (secondWilsonRate secondWilsonRate_pos secondEntropy secondEntropy_pos)

private theorem integral_le_of_local_debit (n : ℕ) (μ : Measure (Field n))
    [IsProbabilityMeasure μ] (f : Field n → ℝ) (w : Plaquette 4 n → ℝ)
    {β u H k α : ℝ} (hu : 0 < u) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hw : ∀ q, 0 ≤ w q) (hcap : ∀ q, α * w q ≤ u)
    (hf : Integrable f μ) (hf1 : ∀ V, f V ≤ 1)
    (hfexp : ∀ V, f V ≤ Real.exp (k + β * ∑ q, w q * plaquetteAction q V))
    (hsource : ∀ a : Plaquette 4 n → ℝ, (∀ q, 0 ≤ a q) → (∀ q, a q ≤ 1) →
      (∫ V, Real.exp (u * β * ∑ q, a q * plaquetteAction q V) ∂μ)
        ≤ Real.exp (H * ∑ q, a q)) :
    (∫ V, f V ∂μ) ≤ Real.exp (α * k + H * ∑ q, α * w q / u) := by
  let a : Plaquette 4 n → ℝ := fun q => α * w q / u
  have ha0 (q : Plaquette 4 n) : 0 ≤ a q := div_nonneg (mul_nonneg hα.1 (hw q)) hu.le
  have ha1 (q : Plaquette 4 n) : a q ≤ 1 := (div_le_iff₀ hu).mpr (by simpa using hcap q)
  let g : Field n → ℝ := fun V => Real.exp (u * β * ∑ q, a q * plaquetteAction q V)
  have hg : Integrable g μ :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun μ (by dsimp [g]; fun_prop)
  have hpoint (V : Field n) : f V ≤ Real.exp (α * k) * g V := by
    have he : Real.exp (α * k) * g V =
        Real.exp (α * (k + β * ∑ q, w q * plaquetteAction q V)) := by
      change Real.exp (α * k) * Real.exp (u * β * ∑ q, a q * plaquetteAction q V) = _
      rw [← Real.exp_add, mul_add]
      congr 2
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      dsimp [a]
      field_simp
    rw [he]
    by_cases hz : 0 ≤ k + β * ∑ q, w q * plaquetteAction q V
    · exact (hf1 V).trans (Real.one_le_exp (mul_nonneg hα.1 hz))
    · have hx : k + β * ∑ q, w q * plaquetteAction q V ≤ 0 := (lt_of_not_ge hz).le
      exact (hfexp V).trans (Real.exp_le_exp.mpr (by
        simpa only [one_mul] using mul_le_mul_of_nonpos_right hα.2 hx))
  calc
    _ ≤ ∫ V, Real.exp (α * k) * g V ∂μ := integral_mono hf (hg.const_mul _) hpoint
    _ ≤ Real.exp (α * k) * Real.exp (H * ∑ q, a q) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hsource a ha0 ha1) (Real.exp_pos _).le
    _ = _ := (Real.exp_add _ _).symm

/-- The curvature debit is paid under the exact second retained law with
both normalized kernels. The tested function can be the conditional
occupation probability of a specified root set. -/
theorem secondLaw_integral_le_of_local_debit (n : ℕ) {β s u k α : ℝ}
    (hβ : 0 < β) (hs : 4 * β ≤ s) (hu : 4 * β ≤ u)
    (f : Field n → ℝ) (w : Plaquette 4 n → ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hw : ∀ q, 0 ≤ w q) (hcap : ∀ q, α * w q ≤ secondWilsonRate)
    (hf : Integrable f (coarseLaw n u (density n β s))) (hf1 : ∀ V, f V ≤ 1)
    (hfexp : ∀ V, f V ≤ Real.exp (k + β * ∑ q, w q * plaquetteAction q V)) :
    (∫ V, f V ∂coarseLaw n u (density n β s)) ≤
      Real.exp (α * k + secondEntropy * ∑ q, α * w q / secondWilsonRate) := by
  let μ := coarseLaw n u (density n β s)
  let _ : IsProbabilityMeasure μ := WilsonBlockElimination.isProbabilityMeasure_normalizedLaw
    volume _ (coarseDensity_pos _ _ _ (density_pos n β s))
  exact integral_le_of_local_debit n μ f w WilsonSecondGeneratedSources.secondWilsonRate_pos
    hα hw hcap hf hf1 hfexp (WilsonSecondGeneratedSources.fractional_wilson_source n hβ hs hu)

/-- The same debit bound under the exact first retained law. -/
theorem firstLaw_integral_le_of_local_debit (n : ℕ) {β s k α : ℝ}
    (hβ : 0 < β) (hs : 4 * β ≤ s)
    (f : Field n → ℝ) (w : Plaquette 4 n → ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hw : ∀ q, 0 ≤ w q) (hcap : ∀ q, α * w q ≤ wilsonRate)
    (hf : Integrable f (coarseLaw n s (wilsonDensity n β))) (hf1 : ∀ V, f V ≤ 1)
    (hfexp : ∀ V, f V ≤ Real.exp (k + β * ∑ q, w q * plaquetteAction q V)) :
    (∫ V, f V ∂coarseLaw n s (wilsonDensity n β)) ≤
      Real.exp (α * k + entropy * ∑ q, α * w q / wilsonRate) := by
  let μ := coarseLaw n s (wilsonDensity n β)
  let _ : IsProbabilityMeasure μ := WilsonBlockElimination.isProbabilityMeasure_normalizedLaw
    volume _ (coarseDensity_pos _ _ _ (wilsonDensity_pos n β))
  have hr : 0 < wilsonRate := div_pos SU2WilsonAssembly.ScaleTwo.TreeGauge.jointSourceScale_pos
    WilsonAveragedSmallLarge.energyWitnessCost_pos
  apply integral_le_of_local_debit n μ f w hr hα hw hcap hf hf1 hfexp
  intro a ha0 ha1
  have h := Mettapedia.ProbabilityTheory.FiniteExponentialSources.fractional_source μ
    univ (fun q V => wilsonRate * β * plaquetteAction q V) (fun _ => entropy) a
    (by intro q; fun_prop) ha0 ha1
    (fun T _ => CompactTransferGap.IntegralKernel.integrable_continuous_fun μ (by fun_prop))
    (fun T _ => by
      have hT := WilsonAveragedSmallLarge.wilson_coarse_energy_source_le n hβ hs T
      simpa only [← mul_sum, sum_const, nsmul_eq_mul, mul_comm, wilsonRate, entropy,
        plaquetteAction_apply] using hT)
  have he (V : Field n) :
      (∑ q, a q * (wilsonRate * β * plaquetteAction q V)) =
        wilsonRate * β * ∑ q, a q * plaquetteAction q V := by
    rw [mul_sum]
    apply sum_congr rfl
    intro q _
    ring
  have hh : (∑ q, a q * entropy) = entropy * ∑ q, a q := by
    rw [← sum_mul, mul_comm]
  simpa only [he, hh] using h.2

/-- The two incoming normalized kernels, before the outgoing step. -/
def secondPrior (n : ℕ) (β s u : ℝ) : C(Field (doubleIndex n), ℝ) :=
  coarseDensity (doubleIndex n) u (WilsonGeneratedSourceEntry.density (doubleIndex n) β s)

lemma secondPrior_pos (n : ℕ) (β s u : ℝ) (U : Field (doubleIndex n)) : 0 < secondPrior n β s u U :=
  coarseDensity_pos _ _ _ (WilsonGeneratedSourceEntry.density_pos _ _ _) U

def thirdWilsonRate : ℝ := secondWilsonRate / energyWitnessCost

def thirdEntropy : ℝ := 1028 * secondEntropy + 32

lemma thirdWilsonRate_pos : 0 < thirdWilsonRate :=
  div_pos secondWilsonRate_pos energyWitnessCost_pos

/-- Selected plaquette sources under the actual third Wilson marginal. -/
theorem third_selected_source (n : ℕ) {β s u v : ℝ} (hβ : 0 < β)
    (hs : 4 * β ≤ s) (hu : 4 * β ≤ u) (hv : 4 * β ≤ v) (T : Finset (Plaquette 4 n)) :
    (∫ V, Real.exp (thirdWilsonRate * β * ∑ p ∈ T, plaquetteAction p V)
      ∂coarseLaw n v (secondPrior n β s u)) ≤ Real.exp (thirdEntropy * T.card) := by
  have hr : secondWilsonRate ≤ 1 := by
    norm_num [secondWilsonRate, WilsonGeneratedSourceEntry.wilsonRate, energyWitnessCost,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.jointSourceScale,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.thermalSourceScale]
  have h := WilsonAveragedSmallLarge.coarse_energy_source_le n hβ hv secondWilsonRate_pos.le
    hr secondEntropy_pos.le (secondPrior n β s u) (secondPrior_pos n β s u) (fun S => by
      simpa only [plaquetteAction_apply, fineLaw, coarseLaw, secondPrior] using
        WilsonSecondGeneratedSources.wilson_source (doubleIndex n) hβ hs hu S) T
  simpa only [thirdWilsonRate, thirdEntropy, plaquetteAction_apply] using h

/-- A simultaneous retained bad-plaquette pattern is paid under the
actual third marginal, with a threshold per plaquette. -/
theorem thirdLaw_plaquette_pattern_le (n : ℕ) {β s u v : ℝ} (hβ : 0 < β)
    (hs : 4 * β ≤ s) (hu : 4 * β ≤ u) (hv : 4 * β ≤ v)
    (T : Finset (Plaquette 4 n)) (threshold : Plaquette 4 n → ℝ) :
    (coarseLaw n v (secondPrior n β s u)).real
      {V | ∀ p ∈ T, threshold p ≤ plaquetteAction p V} ≤
      Real.exp (thirdEntropy * T.card - thirdWilsonRate * β * ∑ p ∈ T, threshold p) := by
  let μ := coarseLaw n v (secondPrior n β s u)
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_normalizedLaw volume _
    (coarseDensity_pos _ _ _ (secondPrior_pos n β s u))
  let X : Field n → ℝ := fun V => ∑ p ∈ T, plaquetteAction p V
  have hi : Integrable (fun V => Real.exp ((thirdWilsonRate*β)*X V)) μ :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by unfold X; fun_prop)
  have hc := _root_.ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ := μ) (X := X)
    (t := thirdWilsonRate * β) (∑ p ∈ T, threshold p) (mul_pos thirdWilsonRate_pos hβ).le hi
  have hm : _root_.ProbabilityTheory.mgf X μ (thirdWilsonRate*β) ≤
      Real.exp (thirdEntropy * T.card) := third_selected_source n hβ hs hu hv T
  have hsub : {V : Field n | ∀ p ∈ T, threshold p ≤ plaquetteAction p V} ⊆
      {V | (∑ p ∈ T, threshold p) ≤ X V} := fun V h => sum_le_sum h
  apply (measureReal_mono (μ := μ) hsub).trans
  apply (hc.trans (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le)).trans_eq
  rw [← Real.exp_add]
  congr 1
  ring

/-- The third retained source charges the mass of fractional plaquette
weights. The three kernel widths can differ. -/
theorem third_fractional_source (n : ℕ) {β s u v : ℝ} (hβ : 0 < β)
    (hs : 4 * β ≤ s) (hu : 4 * β ≤ u) (hv : 4 * β ≤ v) (w : Plaquette 4 n → ℝ)
    (hw0 : ∀ p, 0 ≤ w p) (hw1 : ∀ p, w p ≤ 1) :
    (∫ V, Real.exp (thirdWilsonRate * β * ∑ p, w p * plaquetteAction p V)
      ∂coarseLaw n v (secondPrior n β s u)) ≤ Real.exp (thirdEntropy * ∑ p, w p) := by
  let μ := coarseLaw n v (secondPrior n β s u)
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_normalizedLaw volume _
    (coarseDensity_pos _ _ _ (secondPrior_pos n β s u))
  have h := Mettapedia.ProbabilityTheory.FiniteExponentialSources.fractional_source μ
    univ (fun p V => thirdWilsonRate * β * plaquetteAction p V) (fun _ => thirdEntropy) w
    (by intro p; fun_prop) hw0 hw1
    (fun T _ => CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by fun_prop))
    (fun T _ => by
      simpa only [← mul_sum, sum_const, nsmul_eq_mul, mul_comm] using third_selected_source n hβ hs hu hv T)
  have he (V : Field n) :
      (∑ p, w p * (thirdWilsonRate * β * plaquetteAction p V)) =
        thirdWilsonRate * β * ∑ p, w p * plaquetteAction p V := by
    rw [mul_sum]
    exact sum_congr rfl fun p _ => by ring
  have hf : (∑ p, w p * thirdEntropy) = thirdEntropy * ∑ p, w p := by
    rw [mul_sum]
    exact sum_congr rfl fun p _ => mul_comm _ _
  simpa only [μ, he, hf] using h.2

/-- Integrating a conditional occupation bound pays its actual curvature
debit under the generated outgoing law. The local load has a pointwise
rate cap and the result charges its sum. -/
theorem thirdLaw_integral_le_of_local_debit (n : ℕ) {β s u v k α : ℝ}
    (hβ : 0 < β) (hs : 4 * β ≤ s) (hu : 4 * β ≤ u) (hv : 4 * β ≤ v)
    (f : Field n → ℝ) (w : Plaquette 4 n → ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hw : ∀ p, 0 ≤ w p) (hcap : ∀ p, α * w p ≤ thirdWilsonRate)
    (hf : Integrable f (coarseLaw n v (secondPrior n β s u))) (hf1 : ∀ V, f V ≤ 1)
    (hfexp : ∀ V, f V ≤ Real.exp (k + β * ∑ p, w p * plaquetteAction p V)) :
    (∫ V, f V ∂coarseLaw n v (secondPrior n β s u)) ≤
      Real.exp (α * k + thirdEntropy * ∑ p, α * w p / thirdWilsonRate) := by
  let μ := coarseLaw n v (secondPrior n β s u)
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_normalizedLaw volume _
    (coarseDensity_pos _ _ _ (secondPrior_pos n β s u))
  exact integral_le_of_local_debit n μ f w thirdWilsonRate_pos hα hw hcap hf hf1 hfexp
    (third_fractional_source n hβ hs hu hv)

end Mettapedia.QuantumTheory.YangMills.WilsonRetainedOccupation
