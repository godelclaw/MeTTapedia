/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.Analysis.HilbertQuadraticElimination
import Mathlib.Analysis.InnerProductSpace.Adjoint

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

section SelectedRows

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- A dominated physical row can be read from the reference rows even
when they have a common gauge kernel. The extension off their range
uses the orthogonal projection. -/
theorem exists_contractive_row_factor (L : E →ₗ[ℝ] F) (A : E →ₗ[ℝ] G)
    (h : ∀ x, ‖A x‖ ≤ ‖L x‖) :
    ∃ C : F →L[ℝ] G, ‖C‖ ≤ 1 ∧ ∀ x, C (L x) = A x := by
  have hker : LinearMap.ker L ≤ LinearMap.ker A := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    exact norm_eq_zero.mp (le_antisymm (by simpa only [hx, norm_zero] using h x) (norm_nonneg _))
  let R : L.range →ₗ[ℝ] G := ((LinearMap.ker L).liftQ A hker).comp L.quotKerEquivRange.symm.toLinearMap
  have hR (x : E) (hx : L x ∈ L.range) : R ⟨L x, hx⟩ = A x := by
    simp only [R, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.quotKerEquivRange_symm_apply_image,
      Submodule.liftQ_apply, Submodule.mkQ_apply]
  have hb (v : L.range) : ‖R v‖ ≤ 1 * ‖v‖ := by
    obtain ⟨x, hx⟩ := v.property
    have hx' : L x ∈ L.range := ⟨x, rfl⟩
    have hv : v = ⟨L x, hx'⟩ := Subtype.ext hx.symm
    have he : R v = A x := (congrArg R hv).trans (hR x hx')
    rw [he, one_mul]
    simpa only [hx, Submodule.coe_norm] using h x
  let RC := R.mkContinuous 1 hb
  let C := RC.comp L.range.orthogonalProjectionOnto
  refine ⟨C, ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_, ?_⟩
  · intro y
    exact (hb _).trans (mul_le_mul_of_nonneg_left (L.range.norm_orthogonalProjectionOnto_apply_le y)
      zero_le_one)
  · intro x
    change R (L.range.orthogonalProjectionOnto (L x)) = A x
    have hx : L x ∈ L.range := ⟨x, rfl⟩
    rw [L.range.orthogonalProjectionOnto_mem_subspace_eq_self (⟨L x, hx⟩ : L.range)]
    exact hR x hx

/-- A source restricted to a contraction of the residual rows costs at
most `t / (1 - t)` times its mass at the unsourced center. The source
can have a nonzero affine offset on the fixed coordinates. -/
theorem selected_source_cost_lower (L : E →ₗ[ℝ] F) (C : F →L[ℝ] G)
    (hC : ‖C‖ ≤ 1) (b : F) (x : E) {t : ℝ} (ht : 0 ≤ t) (ht₁ : t < 1) :
    eliminated L b - (t / (1 - t)) * ‖C (residual L b)‖ ^ 2 ≤
      ‖L x + b‖ ^ 2 - t * ‖C (L x + b)‖ ^ 2 := by
  obtain ⟨m, hm⟩ := exists_shift L b
  let a := ‖C (residual L b)‖
  let u := ‖L (x - m)‖
  have ha : 0 ≤ a := norm_nonneg _
  have hu : 0 ≤ u := norm_nonneg _
  have hCnorm (v : F) : ‖C v‖ ≤ ‖v‖ :=
    (C.le_opNorm v).trans (by simpa using mul_le_mul_of_nonneg_right hC (norm_nonneg v))
  have hre : L x + b = residual L b + L (x - m) := by
    simp only [map_sub, hm, residual, sub_neg_eq_add]
    abel
  have hnorm : ‖C (L x + b)‖ ≤ a + u := by
    rw [hre, map_add]
    exact (norm_add_le _ _).trans (add_le_add (le_refl _) (hCnorm _))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hmain : t * (a + u) ^ 2 ≤ u ^ 2 + (t / (1 - t)) * a ^ 2 := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr ht₁)
    calc
      _ ≤ ((1 - t) * u ^ 2 + t * a ^ 2) := by
        nlinarith only [sq_nonneg ((1 - t) * u - t * a)]
      _ = _ := by
        field_simp [ne_of_gt (sub_pos.mpr ht₁)]
  rw [cost_split L b m hm x]
  change _ ≤ eliminated L b + u ^ 2 - t * ‖C (L x + b)‖ ^ 2
  linarith only [mul_le_mul_of_nonneg_left hsq ht, hmain]

end SelectedRows

section PackedMasks

open Finset

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [CompleteSpace F]

private theorem inner_starProjection_self {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (S : Submodule ℝ G) [S.HasOrthogonalProjection] (x : G) :
    ⟪S.starProjection x, x⟫_ℝ = ‖S.starProjection x‖ ^ 2 := by
  simpa only [RCLike.re_to_real, ← Submodule.coe_orthogonalProjectionOnto_apply, Submodule.coe_norm]
    using S.re_inner_starProjection_eq_normSq x

/-- The coordinate regions of a compatible family have a common square
budget before applying the full precision row map. -/
theorem sum_projection_sq_le_of_orthogonal {ι : Type*} (s : Finset ι)
    (V : ι → Submodule ℝ H)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ u ∈ V i, ∀ v ∈ V j, ⟪u, v⟫_ℝ = 0)
    (x : H) : (∑ i ∈ s, ‖(V i).starProjection x‖ ^ 2) ≤ ‖x‖ ^ 2 := by
  classical
  let p (i : ι) := (V i).starProjection x
  have hinner : ⟪∑ i ∈ s, p i, x⟫_ℝ = ∑ i ∈ s, ‖p i‖ ^ 2 := by
    simp only [sum_inner, p, inner_starProjection_self]
  have hsum : ‖∑ i ∈ s, p i‖ ^ 2 = ∑ i ∈ s, ‖p i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    apply Finset.sum_congr rfl
    intro i hi
    rw [inner_sum, Finset.sum_eq_single i, real_inner_self_eq_norm_sq]
    · intro j hj hjne
      exact horth i hi j hj (Ne.symm hjne) _ ((V i).starProjection_apply_mem x)
        _ ((V j).starProjection_apply_mem x)
    · exact fun h => (h hi).elim
  have hn := sq_nonneg ‖x - ∑ i ∈ s, p i‖
  have hr : ⟪x, ∑ i ∈ s, p i⟫_ℝ = ∑ i ∈ s, ‖p i‖ ^ 2 := (real_inner_comm _ _).trans hinner
  rw [norm_sub_sq_real, hr, hsum] at hn
  change (∑ i ∈ s, ‖p i‖ ^ 2) ≤ _
  linarith only [hn]

private theorem image_projection_sq_le (L : H →L[ℝ] F) (V : Submodule ℝ H)
    {γ : ℝ} (hγ : 0 < γ) (hL : ∀ x, γ * ‖x‖ ^ 2 ≤ ‖L x‖ ^ 2) (z : F) :
    γ * ‖(V.map L.toLinearMap).starProjection z‖ ^ 2 ≤ ‖V.starProjection (L.adjoint z)‖ ^ 2 := by
  let W := V.map L.toLinearMap
  let y := W.starProjection z
  obtain ⟨x, hx, hxy⟩ := Submodule.mem_map.mp (W.starProjection_apply_mem z)
  change L x = y at hxy
  have hinner : ⟪y, z⟫_ℝ = ‖y‖ ^ 2 := inner_starProjection_self W z
  have hcross : ‖y‖ ^ 2 ≤ ‖x‖ * ‖V.starProjection (L.adjoint z)‖ := by
    rw [← hinner, ← hxy, ← L.adjoint_inner_right]
    have hp := V.starProjection_inner_eq_zero (L.adjoint z) x hx
    rw [inner_sub_left, sub_eq_zero] at hp
    calc
      _ = ⟪L.adjoint z, x⟫_ℝ := real_inner_comm _ _
      _ = _ := hp
      _ ≤ _ := by simpa only [mul_comm] using real_inner_le_norm (V.starProjection (L.adjoint z)) x
  have hlo := hL x
  rw [hxy] at hlo
  by_cases hy : ‖y‖ = 0
  · change γ * ‖y‖ ^ 2 ≤ _
    rw [hy, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact sq_nonneg _
  have hpos : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy))
  have hsq := pow_le_pow_left₀ (sq_nonneg ‖y‖) hcross 2
  rw [mul_pow] at hsq
  have h := (mul_le_mul_of_nonneg_left hsq hγ.le).trans
    (by simpa only [← mul_assoc] using
      mul_le_mul_of_nonneg_right hlo (sq_nonneg ‖V.starProjection (L.adjoint z)‖))
  change γ * ‖y‖ ^ 2 ≤ _
  exact le_of_mul_le_mul_right (by nlinarith only [h]) hpos

/-- The recomputed regional centers share one bound under a common
coercive row map. The packing hypothesis applies in coordinate space,
where disjoint coordinate masks are orthogonal. -/
theorem sum_image_projection_sq_le {ι : Type*} (s : Finset ι) (V : ι → Submodule ℝ H)
    (L : H →L[ℝ] F) {γ m : ℝ} (hγ : 0 < γ) (hm : 0 ≤ m)
    (hL : ∀ x, γ * ‖x‖ ^ 2 ≤ ‖L x‖ ^ 2)
    (hV : ∀ x, (∑ i ∈ s, ‖(V i).starProjection x‖ ^ 2) ≤ m * ‖x‖ ^ 2) (z : F) :
    (∑ i ∈ s, ‖((V i).map L.toLinearMap).starProjection z‖ ^ 2) ≤
      (m * ‖L‖ ^ 2 / γ) * ‖z‖ ^ 2 := by
  have hsum : γ * (∑ i ∈ s, ‖((V i).map L.toLinearMap).starProjection z‖ ^ 2) ≤
      m * ‖L.adjoint z‖ ^ 2 := by
    rw [mul_sum]
    exact (Finset.sum_le_sum fun i _ => image_projection_sq_le L (V i) hγ hL z).trans (hV _)
  have hadj : ‖L.adjoint z‖ ≤ ‖L‖ * ‖z‖ := by
    simpa only [ContinuousLinearMap.adjoint.norm_map] using L.adjoint.le_opNorm z
  have hnorm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hadj 2) hm
  rw [mul_pow] at hnorm
  apply le_of_mul_le_mul_left _ hγ
  calc
    _ ≤ m * (‖L‖ ^ 2 * ‖z‖ ^ 2) := hsum.trans hnorm
    _ = _ := by field_simp

/-- Joint bound for selected rows evaluated at different conditional
centers of the same quadratic action. No independence of the masks'
induced boundary fields is asserted. -/
theorem sum_masked_residual_rows_sq_le {ι : Type*} (s : Finset ι) (V : ι → Submodule ℝ H)
    (L : H →L[ℝ] F) {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)]
    [∀ i, NormedSpace ℝ (G i)] (C : ∀ i, F →L[ℝ] G i)
    {γ m q : ℝ} (hγ : 0 < γ) (hm : 0 ≤ m)
    (hL : ∀ x, γ * ‖x‖ ^ 2 ≤ ‖L x‖ ^ 2)
    (hV : ∀ x, (∑ i ∈ s, ‖(V i).starProjection x‖ ^ 2) ≤ m * ‖x‖ ^ 2)
    (hC : ∀ i ∈ s, ‖C i‖ ≤ 1)
    (hs : ∀ x, (∑ i ∈ s, ‖C i x‖ ^ 2) ≤ q * ‖x‖ ^ 2) (z : F) :
    (∑ i ∈ s, ‖C i (z - ((V i).map L.toLinearMap).starProjection z)‖ ^ 2) ≤
      2 * (q + m * ‖L‖ ^ 2 / γ) * ‖z‖ ^ 2 := by
  let p (i : ι) := ((V i).map L.toLinearMap).starProjection z
  have hpoint (i : ι) (hi : i ∈ s) : ‖C i (z - p i)‖ ^ 2 ≤
      2 * (‖C i z‖ ^ 2 + ‖p i‖ ^ 2) := by
    have hc : ‖C i (p i)‖ ≤ ‖p i‖ := ((C i).le_opNorm _).trans
      (by simpa using mul_le_mul_of_nonneg_right (hC i hi) (norm_nonneg _))
    have h := (norm_sub_le (C i z) (C i (p i))).trans (add_le_add (le_refl _) hc)
    rw [← map_sub] at h
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by nlinarith only [sq_nonneg (‖C i z‖ - ‖p i‖)])
  calc
    _ ≤ ∑ i ∈ s, 2 * (‖C i z‖ ^ 2 + ‖p i‖ ^ 2) := Finset.sum_le_sum hpoint
    _ = 2 * ((∑ i ∈ s, ‖C i z‖ ^ 2) + ∑ i ∈ s, ‖p i‖ ^ 2) := by
      rw [← mul_sum, sum_add_distrib]
    _ ≤ 2 * (q * ‖z‖ ^ 2 + (m * ‖L‖ ^ 2 / γ) * ‖z‖ ^ 2) := mul_le_mul_of_nonneg_left
      (add_le_add (hs z) (sum_image_projection_sq_le s V L hγ hm hL hV z)) (by norm_num)
    _ = _ := by ring

/-- All the source-induced decreases of regional minima fit in the
same reference energy. Each trial is on its own actual affine fiber. -/
theorem sum_masked_source_gain_le {ι : Type*} (s : Finset ι) (V : ι → Submodule ℝ H)
    (L : H →L[ℝ] F) {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)]
    [∀ i, InnerProductSpace ℝ (G i)] (C : ∀ i, F →L[ℝ] G i)
    {γ m q t : ℝ} (hγ : 0 < γ) (hm : 0 ≤ m) (ht : 0 ≤ t) (ht₁ : t < 1)
    (hL : ∀ x, γ * ‖x‖ ^ 2 ≤ ‖L x‖ ^ 2)
    (hV : ∀ x, (∑ i ∈ s, ‖(V i).starProjection x‖ ^ 2) ≤ m * ‖x‖ ^ 2)
    (hC : ∀ i ∈ s, ‖C i‖ ≤ 1)
    (hs : ∀ x, (∑ i ∈ s, ‖C i x‖ ^ 2) ≤ q * ‖x‖ ^ 2) (z : F) (x : ∀ i, V i) :
    (∑ i ∈ s, (eliminated (L.toLinearMap.comp (V i).subtype) z -
      (‖L (x i) + z‖ ^ 2 - t * ‖C i (L (x i) + z)‖ ^ 2))) ≤
      (t / (1 - t)) * (2 * (q + m * ‖L‖ ^ 2 / γ) * ‖z‖ ^ 2) := by
  calc
    _ ≤ ∑ i ∈ s, (t / (1 - t)) * ‖C i (z - ((V i).map L.toLinearMap).starProjection z)‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      have h := selected_source_cost_lower (L.toLinearMap.comp (V i).subtype) (C i) (hC i hi)
        z (x i) ht ht₁
      simp only [residual, LinearMap.range_comp, Submodule.range_subtype, LinearMap.comp_apply,
        ContinuousLinearMap.coe_coe, Submodule.subtype_apply] at h
      linarith only [h]
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_masked_residual_rows_sq_le s V L C hγ hm hL hV hC hs z)
        (div_nonneg ht (sub_nonneg.mpr ht₁.le))

end PackedMasks

end Mettapedia.Analysis.HilbertQuadraticElimination
