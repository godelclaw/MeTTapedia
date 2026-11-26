/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonBlockElimination

/-!
# Conditional partitions for guarded Wilson detours

Reweighting by a conditional partition ratio preserves the exact endpoint
marginal while keeping the original variables in the integrating law.
When the interior mean is nearly constant in the exterior, its covariance
and its third cumulant with exterior marks have the same small factor.
-/

noncomputable section
set_option autoImplicit false

open Finset MeasureTheory

namespace Mettapedia.QuantumTheory.YangMills.WilsonGuardedDetourComparison

open WilsonBlockElimination

section ProductFibers

/-- At a fixed exterior, disjoint conditional regions carry the product
of the ratios of their actual partitions. -/
theorem integral_separated_ratios {ι : Type*} [Fintype ι] {I : ι → Type*}
    [∀ i, MeasurableSpace (I i)] (ν : ∀ i, Measure (I i))
    [∀ i, IsProbabilityMeasure (ν i)]
    (A B : ∀ i, I i → ℝ) (hA : ∀ i, (∫ x, A i x ∂ν i) ≠ 0) :
    (∫ p : ∀ i, I i, (∏ i, A i (p i)) *
      (∏ i, (∫ x, B i x ∂ν i) / (∫ x, A i x ∂ν i)) ∂(Measure.pi ν)) =
      ∫ p : ∀ i, I i, ∏ i, B i (p i) ∂(Measure.pi ν) := by
  rw [integral_mul_const, integral_fintype_prod_eq_prod (μ := ν) A,
    integral_fintype_prod_eq_prod (μ := ν) B, ← Finset.prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ (hA i)]

end ProductFibers

section Exterior

variable {Y X : Type*} [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : Measure Y) (ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology X] in
/-- Keeping the conditional partition ratio in the joint weight gives
the changed marginal, with an arbitrary common exterior multiplier. -/
theorem marginal_mul_fiberRatio (A B : C(Y × X, ℝ)) (hA : ∀ p, 0 < A p)
    (M : C(Y, ℝ)) :
    let R : C(Y, ℝ) :=
      ⟨fun y => marginal ν B y / marginal ν A y,
        (marginal ν B).continuous.div (marginal ν A).continuous
          (fun y => (marginal_pos ν A hA y).ne')⟩
    marginal ν (A * lift (R * M)) = marginal ν B * M := by
  intro R
  ext y
  change (∫ x, A (y, x) * (R y * M y) ∂ν) = marginal ν B y * M y
  rw [integral_mul_const]
  change marginal ν A y * (marginal ν B y / marginal ν A y * M y) = _
  rw [← mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ (marginal_pos ν A hA y).ne']

omit [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology X] in
private theorem project_mul_lift (W F : C(Y × X, ℝ)) (hW : ∀ p, 0 < W p)
    (G : C(Y, ℝ)) :
    project ν W hW (F * lift G) = project ν W hW F * G := by
  ext y
  change (∫ x, W (y, x) * (F (y, x) * G y) ∂ν) / marginal ν W y =
    ((∫ x, W (y, x) * F (y, x) ∂ν) / marginal ν W y) * G y
  simp_rw [← mul_assoc, integral_mul_const]
  ring

private theorem covariance_exterior (W F : C(Y × X, ℝ)) (hW : ∀ p, 0 < W p)
    (G : C(Y, ℝ)) :
    covariance (μ.prod ν) W F (lift G) =
      covariance μ (marginal ν W) (project ν W hW F) G := by
  rw [covariance_decomposition μ ν W hW, project_lift]
  have hz : fiberCovariance ν W hW F (lift G) = 0 := by
    rw [fiberCovariance, project_mul_lift, project_lift, sub_self]
  simp [hz, expectation]

/-- A screened mean can be paired with any exterior observable under the
same normalized joint law. -/
theorem abs_covariance_exterior_le (W F : C(Y × X, ℝ)) (hW : ∀ p, 0 < W p)
    (G : C(Y, ℝ)) {c ε B : ℝ}
    (hF : ∀ y, |project ν W hW F y - c| ≤ ε) (hG : ∀ y, |G y| ≤ B) :
    |covariance (μ.prod ν) W F (lift G)| ≤ 2 * ε * B := by
  rw [covariance_exterior μ ν W F hW G]
  let A := marginal ν W
  let f := project ν W hW F
  let P := expectationLinear μ A
  have hunit : P 1 = 1 := expectation_one μ A (marginal_pos ν W hW)
  have he : covariance μ A f G = covariance μ A (f - c • 1) G := by
    change P (f * G) - P f * P G =
      P ((f - c • 1) * G) - P (f - c • 1) * P G
    simp only [sub_mul, smul_mul_assoc, one_mul, map_sub, map_smul, hunit, smul_eq_mul]
    ring
  rw [he]
  obtain ⟨y₀⟩ := nonempty_of_isProbabilityMeasure μ
  apply abs_covariance_le μ A _ _ (marginal_pos ν W hW)
  · exact (abs_nonneg _).trans (hF y₀)
  · exact (abs_nonneg _).trans (hG y₀)
  · intro y
    simpa [f] using hF y
  · exact hG

/-- The same screen pays a third cumulant against two exterior scores,
also when their supports overlap or they are the same mark. -/
theorem abs_thirdCumulant_exterior_le (W F : C(Y × X, ℝ)) (hW : ∀ p, 0 < W p)
    (G H : C(Y, ℝ)) {c ε B D : ℝ}
    (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hF : ∀ y, |project ν W hW F y - c| ≤ ε)
    (hG : ∀ y, |G y| ≤ B) (hH : ∀ y, |H y| ≤ D) :
    |thirdCumulant (μ.prod ν) W F (lift G) (lift H)| ≤ 6 * ε * B * D := by
  have hprod : lift G * lift H = (lift (G * H) : C(Y × X, ℝ)) := by ext; rfl
  have hGH (y : Y) : |(G * H) y| ≤ B * D := by
    rw [ContinuousMap.mul_apply, abs_mul]
    exact mul_le_mul (hG y) (hH y) (abs_nonneg _) hB
  have h₁ := abs_covariance_exterior_le μ ν W F hW (G * H) hF hGH
  have h₂ := abs_covariance_exterior_le μ ν W F hW H hF hH
  have h₃ := abs_covariance_exterior_le μ ν W F hW G hF hG
  have h₂' := mul_le_mul
    (abs_expectation_le (μ.prod ν) W (lift G) hW (fun p => hG p.1))
    h₂ (abs_nonneg _) hB
  have h₃' := mul_le_mul
    (abs_expectation_le (μ.prod ν) W (lift H) hW (fun p => hH p.1))
    h₃ (abs_nonneg _) hD
  rw [thirdCumulant_eq_covariances, hprod]
  let x := covariance (μ.prod ν) W F (lift (G * H))
  let y := expectation (μ.prod ν) W (lift G) * covariance (μ.prod ν) W F (lift H)
  let z := expectation (μ.prod ν) W (lift H) * covariance (μ.prod ν) W F (lift G)
  change |x - y - z| ≤ _
  calc
    |x - y - z| ≤ |x - y| + |z| := abs_sub _ _
    _ ≤ |x| + |y| + |z| := add_le_add (abs_sub x y) le_rfl
    _ ≤ 2 * ε * (B * D) + B * (2 * ε * D) + D * (2 * ε * B) := by
      dsimp [x, y, z]
      rw [abs_mul, abs_mul]
      exact add_le_add (add_le_add h₁ h₂') h₃'
    _ = _ := by ring

end Exterior

end Mettapedia.QuantumTheory.YangMills.WilsonGuardedDetourComparison
