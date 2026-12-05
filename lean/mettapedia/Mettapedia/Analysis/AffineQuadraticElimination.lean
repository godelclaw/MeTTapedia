/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.Analysis.HilbertQuadraticElimination

/-!
# Exact quadratic elimination on an affine fiber

Restricting the free variables leaves the full eliminated cost and a
nonnegative quadratic in the displacement from its minimizing shift.
A trial changes that displacement unless its held profile moves with
the shift.
-/

set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace

namespace Mettapedia.Analysis.HilbertQuadraticElimination

variable {E F W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

theorem eliminated_nonneg (L : E →ₗ[ℝ] F) (b : F) : 0 ≤ eliminated L b :=
  sq_nonneg _

theorem eliminated_affine_eq (L : E →ₗ[ℝ] F) (J : W →ₗ[ℝ] E)
    (b : F) (z m : E) (hm : L m = -L.range.starProjection b) :
    eliminated (L.comp J) (b + L z) =
      eliminated L b + eliminated (L.comp J) (L (z - m)) := by
  let L' := L.comp J
  let b₁ := b + L z
  let b₂ := L (z - m)
  have htrial (w : W) : ‖L' w + b₁‖ ^ 2 = eliminated L b + ‖L' w + b₂‖ ^ 2 := by
    rw [show L' w + b₁ = L (z + J w) + b by simp only [L', b₁, LinearMap.comp_apply, map_add]; abel,
      cost_split L b m hm (z + J w)]
    rw [show L (z + J w - m) = L' w + b₂ by
      simp only [L', b₂, LinearMap.comp_apply, map_sub, map_add]
      abel]
  obtain ⟨u, hu⟩ := exists_shift L' b₁
  obtain ⟨v, hv⟩ := exists_shift L' b₂
  have hu' : ‖L' u + b₁‖ ^ 2 = eliminated L' b₁ := by
    simpa using cost_split L' b₁ u hu u
  have hv' : ‖L' v + b₂‖ ^ 2 = eliminated L' b₂ := by
    simpa using cost_split L' b₂ v hv v
  change eliminated L' b₁ = eliminated L b + eliminated L' b₂
  apply le_antisymm
  · simpa only [htrial v, hv'] using eliminated_le L' b₁ v
  · rw [← hu', htrial]
    exact add_le_add (le_refl _) (eliminated_le L' b₂ u)

theorem residual_add (L : E →ₗ[ℝ] F) (b c : F) :
    residual L (b + c) = residual L b + residual L c := by
  simp only [residual, map_add]
  abel

theorem residual_smul (L : E →ₗ[ℝ] F) (t : ℝ) (b : F) :
    residual L (t • b) = t • residual L b := by
  simp only [residual, map_smul, smul_sub]

theorem eliminated_smul (L : E →ₗ[ℝ] F) (t : ℝ) (b : F) :
    eliminated L (t • b) = t ^ 2 * eliminated L b := by
  simp only [eliminated, residual_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- The quadratic response of the affine minimum is independent of the
fixed part of the affine forcing. -/
theorem eliminated_symmetric_second (L : E →ₗ[ℝ] F) (b c : F) (t : ℝ) :
    eliminated L (b + t • c) + eliminated L (b - t • c) - 2 * eliminated L b =
      2 * t ^ 2 * eliminated L c := by
  have hd : residual L (b - t • c) = residual L b - t • residual L c := by
    rw [sub_eq_add_neg, ← neg_smul, residual_add, residual_smul, neg_smul, ← sub_eq_add_neg]
  simp only [eliminated, residual_add, residual_smul, hd, norm_add_sq_real, norm_sub_sq_real,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

end Mettapedia.Analysis.HilbertQuadraticElimination
