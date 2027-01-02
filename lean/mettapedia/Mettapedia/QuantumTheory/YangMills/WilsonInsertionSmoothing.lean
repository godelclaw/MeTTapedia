/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonLocalInsertions
import Mettapedia.ProbabilityTheory.GaussianBoundedSmoothing

/-!
# Gaussian smoothing of bounded Wilson insertion products

Products of the actual cutoff Wilson, normalized kernel and Haar remainders
are bounded by `(2*thermalBudget beta p)^I.card`, including overlapping
supports and either sign of the remainder. Along any measurable real field
line, Gaussian convolution therefore has derivatives of every order k
bounded by `k!*(2*thermalBudget beta p)^I.card*exp(1/2)/(sqrt c)^k`.
The real convolution is identified exactly with its translated Gaussian
integral. The variance c is positive, with constants independent of volume,
retained field, field line and derivative center.

This smooths bounded insertion products under an auxiliary Gaussian. It does
not assert higher derivatives of the unsmoothed cutoff, a forest expansion,
or a normalized comparison with the actual generated Haar measure. No
large-field activity bound is inferred from a centered Gaussian L1 estimate.
-/

noncomputable section
set_option autoImplicit false
open Finset MeasureTheory
open scoped Classical NNReal Topology
namespace Mettapedia.QuantumTheory.YangMills.WilsonInsertionSmoothing
open StrongCouplingCrossing SU2WilsonBlockPilot SU2WilsonCoordinates
open SU2WilsonAveragedRooted WilsonConditionalCenter WilsonConditionalThird
open WilsonConvexCompletion WilsonLocalInsertions
open Mettapedia.ProbabilityTheory.GaussianBoundedSmoothing

def factorProduct (n : ℕ) (β α r σ : ℝ) (V : Link 4 n → SU2)
    (I : Finset (Index n)) (B : Tangent n) : ℂ :=
  ∏ f ∈ I, ((Real.exp (σ * regularTerm n β α r V f B)-1 : ℝ) : ℂ)

lemma factorProduct_measurable (n : ℕ) (β α σ : ℝ) {r : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1/132) (V : Link 4 n → SU2) (I : Finset (Index n)) :
    Measurable (factorProduct n β α r σ V I) := by
  have hm (f : Index n) := (regularTerm_smooth n β α hr hr1 V f).continuous.measurable
  unfold factorProduct
  fun_prop

theorem factorProduct_bound (n : ℕ) {β α p σ : ℝ}
    (hβ : 1 ≤ β) (hα0 : 0 ≤ α) (hα8 : α ≤ 8) (hσ : |σ| ≤ 1)
    (hp : 0 < p) (hlarge : (132*p)^2 ≤ β) (hsmall : thermalBudget β p ≤ 1)
    (V : Link 4 n → SU2) (I : Finset (Index n)) (B : Tangent n) :
    ‖factorProduct n β α (p/Real.sqrt β) σ V I B‖ ≤ (2*thermalBudget β p)^I.card := by
  have hb (f : Index n) :
      ‖((Real.exp (σ*regularTerm n β α (p/Real.sqrt β) V f B)-1:ℝ):ℂ)‖ ≤
        2*thermalBudget β p := by
    have hh := regularTerm_thermal n hβ hα0 hα8 hp hlarge V f B
    have hs : |σ*regularTerm n β α (p/Real.sqrt β) V f B| ≤ thermalBudget β p := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right hσ (abs_nonneg _)).trans (by simpa using hh)
    simpa only [Complex.norm_real, Real.norm_eq_abs] using
      (Real.abs_exp_sub_one_le (hs.trans hsmall)).trans
        (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ)≤2))
  unfold factorProduct
  apply (Finset.norm_prod_le I _).trans
  simpa using Finset.prod_le_prod₀ (fun f _ => norm_nonneg _) (fun f _ => hb f)

/-- Bounds at all orders belong to the smoothed insertion product. -/
theorem smoothed_product_derivative (n : ℕ) {β α p σ : ℝ}
    (hβ : 1 ≤ β) (hα0 : 0 ≤ α) (hα8 : α ≤ 8) (hσ : |σ| ≤ 1)
    (hp : 0 < p) (hlarge : (132*p)^2 ≤ β) (hsmall : thermalBudget β p ≤ 1)
    (V : Link 4 n → SU2) (I : Finset (Index n))
    (ξ : ℝ → Tangent n) (hξ : Measurable ξ) (c : ℝ≥0) (hc : c ≠ 0)
    (x : ℝ) (k : ℕ) :
    ‖iteratedDeriv k (smooth (factorProduct n β α (p/Real.sqrt β) σ V I ∘ ξ) c) (x:ℂ)‖ ≤
      k.factorial * ((2*thermalBudget β p)^I.card * Real.exp (1/2)) / (Real.sqrt c)^k := by
  have hβ0 : 0 < β := by linarith only [hβ]
  have hm := (factorProduct_measurable n β α σ (div_pos hp (Real.sqrt_pos.mpr hβ0))
    (thermal_radius hp.le hlarge hβ0) V I).comp hξ
  apply smooth_cauchy_sqrt _ hm c hc _ _ x k
  · unfold thermalBudget
    positivity [localThirdBudget_pos]
  · intro t
    exact factorProduct_bound n hβ hα0 hα8 hσ hp hlarge hsmall V I (ξ t)

theorem smoothed_product_real (n : ℕ) (β α σ : ℝ) {r : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1/132) (V : Link 4 n → SU2) (I : Finset (Index n))
    (ξ : ℝ → Tangent n) (hξ : Measurable ξ) (c : ℝ≥0) (hc : c ≠ 0) (x : ℝ) :
    smooth (factorProduct n β α r σ V I ∘ ξ) c (x:ℂ) =
      ∫t, factorProduct n β α r σ V I (ξ (t+x)) ∂ProbabilityTheory.gaussianReal 0 c :=
  smooth_real_translate _ ((factorProduct_measurable n β α σ hr hr1 V I).comp hξ) c hc x

end Mettapedia.QuantumTheory.YangMills.WilsonInsertionSmoothing
