-- Copyright (c) 2026 Scott Armstrong and Vlad Vicol.
-- Released under Apache 2.0 license.
-- Adapted full-fluid consumers by MeTTapedia contributors.

import MettapediaNS.CIVImportedEndpoint

/-!
# A bounded annulus for the original suitable fluid

The covering and regular-sphere arguments reuse Armstrong and Vicol's
`CIV.Main.TimeZeroSingularSetNull` and `CIV.Regularity.RegularSphereFull`.
Their actual gradient criterion needs preterminal velocity continuity,
not joint smoothness of a chosen pressure representative. Terminal energy
and suitability remain explicit. No symmetry of the full fluid is used.
This does not remove the pressure hypotheses of the later derivative estimate.
-/

set_option autoImplicit false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVImportedAnnulus

open MeasureTheory Set Filter
open CKN CKN.Foundation.Parabolic CIV CIVImportedEndpoint
open scoped ENNReal Topology

/-- The actual unforced fluid's terminal singular slice is null without
assuming that its pressure gauge is jointly smooth. -/
theorem original_unforced_singular_slice_null
    {q : ℝ} {u : ParabolicPoint → Vec3} {D : ParabolicPoint → Fin 3 → Vec3}
    {p : ParabolicPoint → ℝ}
    (hsol : CKN.IsSuitableWeakSolution (vec3Ball 0 1) (Ioo (-1) 0) q u D p 0)
    (henergy : CIV.GlobalEnergyClass u D p)
    (hcont : ContinuousOn (fun z : Vec3 × ℝ => u z) CIV.unitCylinder) :
    μH[1] (CIV.singularSlice u ∩ vec3Ball 0 1) = 0 := by
  have hq : (5 : ℝ) / 2 < q := hsol.2.2.2.1
  obtain ⟨ε, hε, hcriterion⟩ := CIV.le_limsup_gradient_of_mem_singularSlice q hq
  have hfin : (∫⁻ z in CIV.unitCylinder, ‖D z‖ₑ ^ (2 : ℝ)) < ⊤ :=
    CIV.lintegral_gradSq_lt_top henergy
  have hdens : ∀ x ∈ CIV.singularSlice u ∩ vec3Ball (0 : Vec3) 1, ∀ r₀ : ℝ, 0 < r₀ →
      ∃ r : ℝ, 0 < r ∧ r < r₀ ∧ ENNReal.ofReal (ε / 18 * r) ≤
        ∫⁻ z in vec3Ball x r ×ˢ Ioo (-(r ^ 2)) 0, ‖D z‖ₑ ^ (2 : ℝ) := by
    intro x hx r₀ hr₀
    exact CIV.density_of_le_limsup hε
      (hcriterion u D p 0 hsol henergy zero_force_c2 hcont x hx.2 hx.1) r₀ hr₀
  have hresult := CIV.hausdorffMeasure_one_null_of_gradient_density u D
    (CIV.singularSlice u ∩ vec3Ball 0 1) (ε / 18) (div_pos hε (by norm_num)) hfin hdens
  rwa [Set.inter_assoc, Set.inter_self] at hresult

/-- A bounded annulus for the same full fluid, obtained from its genuine
terminal energy and local suitability. Pressure smoothness is not an input. -/
theorem original_unforced_annulus_bound
    {q : ℝ} {u : ParabolicPoint → Vec3} {D : ParabolicPoint → Fin 3 → Vec3}
    {p : ParabolicPoint → ℝ}
    (hsol : CKN.IsSuitableWeakSolution (vec3Ball 0 1) (Ioo (-1) 0) q u D p 0)
    (henergy : CIV.GlobalEnergyClass u D p)
    (hcont : ContinuousOn (fun z : Vec3 × ℝ => u z) CIV.unitCylinder)
    (R₁ R₀ : ℝ) (hR₁ : 0 ≤ R₁) (hR₁R₀ : R₁ < R₀) (hR₀ : R₀ < 1) :
    ∃ Rlo Rhi t₀ M : ℝ, R₁ < Rlo ∧ Rlo < Rhi ∧ Rhi < R₀ ∧ t₀ ∈ Ioo (-1 : ℝ) 0 ∧
      ∀ x : Vec3, Rlo < vec3EuclideanNorm x → vec3EuclideanNorm x < Rhi →
        ∀ t ∈ Ioo t₀ (0 : ℝ), vec3EuclideanNorm (u (x, t)) ≤ M := by
  have hnull := original_unforced_singular_slice_null hsol henergy hcont
  have hae : ∀ᵐ R : ℝ, ∀ x : Vec3,
      x ∈ CIV.singularSlice u ∩ vec3Ball (0 : Vec3) 1 → vec3EuclideanNorm x ≠ R := by
    have h := CIV.ae_notMem_image_of_hausdorffMeasure_one_eq_zero
      CIV.vec3EuclideanNorm_lipschitzWith hnull
    filter_upwards [h] with R hR x hx heq
    exact hR ⟨x, hx, heq⟩
  have hIooPos : volume (Ioo R₁ R₀) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (by linarith only [hR₁R₀])).ne'
  have hexists : ∃ R ∈ Ioo R₁ R₀, ∀ x : Vec3, x ∈ singularSlice u ∩ vec3Ball (0 : Vec3) 1 →
      vec3EuclideanNorm x ≠ R := by
    by_contra hcon
    push Not at hcon
    have hsub : Ioo R₁ R₀ ⊆ {R : ℝ | ¬ ∀ x : Vec3, x ∈ singularSlice u ∩ vec3Ball (0 : Vec3) 1 →
        vec3EuclideanNorm x ≠ R} := by
      intro R hR hp
      obtain ⟨x, hx, hxeq⟩ := hcon R hR
      exact hp x hx hxeq
    have hnullset : volume {R : ℝ | ¬ ∀ x : Vec3, x ∈ singularSlice u ∩ vec3Ball (0 : Vec3) 1 →
        vec3EuclideanNorm x ≠ R} = 0 := ae_iff.mp hae
    have hle : volume (Ioo R₁ R₀) ≤
        volume {R : ℝ | ¬ ∀ x : Vec3, x ∈ singularSlice u ∩ vec3Ball (0 : Vec3) 1 →
          vec3EuclideanNorm x ≠ R} := measure_mono hsub
    rw [hnullset] at hle
    exact hIooPos (le_antisymm hle zero_le)
  obtain ⟨R, hRmem, hRprop⟩ := hexists
  have hRpos : 0 < R := lt_of_le_of_lt hR₁ hRmem.1
  have hRlt1 : R < 1 := lt_trans hRmem.2 hR₀
  have hdisj : ∀ x : Vec3, vec3EuclideanNorm x = R → x ∉ singularSlice u := by
    intro x hxeq hxsing
    have hxball : x ∈ vec3Ball (0 : Vec3) 1 := by
      rw [mem_vec3Ball, sub_zero, hxeq]
      exact hRlt1
    exact hRprop x ⟨hxsing, hxball⟩ hxeq
  obtain ⟨δ, t₀, M, hδpos, ht₀, hbound⟩ := exists_annulus_bound_of_sphere_disjoint hRpos hdisj
  set δ' : ℝ := min δ (min ((R - R₁) / 2) ((R₀ - R) / 2)) with hδ'def
  have hδ'pos : 0 < δ' :=
    lt_min hδpos (lt_min (by linarith only [hRmem.1]) (by linarith only [hRmem.2]))
  have hδ'δ : δ' ≤ δ := min_le_left _ _
  have hδ'left : δ' ≤ (R - R₁) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ'right : δ' ≤ (R₀ - R) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨R - δ', R + δ', t₀, M, ?_, ?_, ?_, ht₀, ?_⟩
  · linarith only [hδ'left, hRmem.1]
  · linarith only [hδ'pos]
  · linarith only [hδ'right, hRmem.2]
  · intro x hxlo hxhi t ht
    refine hbound x ?_ ?_ t ht
    · linarith only [hxlo, hδ'δ]
    · linarith only [hxhi, hδ'δ]

end Mettapedia.FluidDynamics.NavierStokes.CIVImportedAnnulus
