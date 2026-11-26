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
Wilson source pay the debit at a smaller rate. The two instances use the
first and second normalized averaged Wilson marginals.
-/

noncomputable section
set_option autoImplicit false

open Finset MeasureTheory

namespace Mettapedia.QuantumTheory.YangMills.WilsonRetainedOccupation

open StrongCouplingCrossing SU2WilsonAveragedBlock
open SU2WilsonAssembly.ScaleTwo (plaquetteAction plaquetteAction_apply)
open WilsonGeneratedSourceEntry (density density_pos wilsonRate entropy)
open WilsonSecondGeneratedSources (secondWilsonRate secondEntropy)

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

end Mettapedia.QuantumTheory.YangMills.WilsonRetainedOccupation
