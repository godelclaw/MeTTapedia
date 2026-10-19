import MettapediaNS.CIVActualCompression
import MettapediaNS.CIVActualRecedingDepletion

/-!
# The same physical observer in both axis geometries

Every sequence of physical centers has a subsequence on which the four
normalized meridional quantities vanish. A bounded normalized distance
uses the actual finite-axis observer, including its true axis value.
Otherwise the translated receding-axis observer applies at offset zero.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVMeridionalPointLimits

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.ProblemStatement
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint)
open _root_.NavierStokes.AxisymmetricResidual (pack)
open CIVCirculation CIVComponentRescaling CIVPartialDiffusion CIVAngularEquation CIVAngularSmooth
open CIVRecedingGeometry CIVRecedingPhysicalObservers CIVMeridianProfiles
open scoped Topology ContDiff

/-- A frequently bounded normalized distance has a bounded strict
subsequence. If no such level exists, the distance itself tends to infinity. -/
theorem bounded_subsequence_or_receding (a : ℕ → ℝ) :
    (∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ L : ℝ, ∀ n, a (κ n) ≤ L) ∨
      Tendsto a atTop atTop := by
  classical
  by_cases hb : ∃ L : ℝ, ∃ᶠ n in atTop, a n ≤ L
  · obtain ⟨L, hL⟩ := hb
    obtain ⟨κ, hκ, ha⟩ := extraction_of_frequently_atTop hL
    exact Or.inl ⟨κ, hκ, L, ha⟩
  · right
    apply Filter.tendsto_atTop.mpr
    intro L
    have hn : ¬ ∃ᶠ n in atTop, a n ≤ L := fun h => hb ⟨L, h⟩
    filter_upwards [not_frequently.mp hn] with n hn
    exact (lt_of_not_ge hn).le

/-- One original local fluid supplies point-sequence depletion in both
geometries. Its actual centers and physical derivatives are unchanged. -/
theorem original_point_depletion_subsequence
    {u : VelocityField} {p : PressureField} {ℓ a c : ℕ → ℝ} {r M C h ε : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r))
    (hp : ∀ s ∈ Ioo (-(r ^ 2)) 0,
      ContDiffOn ℝ 1 (fun y : Space => p (s, y)) (ball (0 : Space) r))
    (heq : ∀ s ∈ Ioo (-(r ^ 2)) 0, ∀ y ∈ ball (0 : Space) r,
      navierStokesResidual u p s y = 0)
    (hdiv : ∀ z ∈ CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r, spatialDivergence u z.1 z.2 = 0)
    (hE : ∀ᵐ z ∂volume.restrict (CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r), weightedDefect u z ≤ ε)
    (hε : 0 ≤ ε)
    (hbound : ∀ z : ProfilePoint,
      (z.1, pack z.2.1 0 z.2.2) ∈ CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r →
      0 ≤ z.2.1 → ∀ i : Fin 3,
      |component (meanVelocity u) i z| ≤ C * (-z.1) ^ (-componentWeight h i) ∧
      (∀ j : Fin 2, |directional (spaceDirection j) (component (meanVelocity u) i) z| ≤
        C * (-z.1) ^ (-(componentWeight h i + spaceWeight h j / 2))) ∧
      (∀ j k : Fin 2, |directional (spaceDirection j)
        (directional (spaceDirection k) (component (meanVelocity u) i)) z| ≤
        C * (-z.1) ^ (-(componentWeight h i + spaceWeight h j / 2 + spaceWeight h k / 2))))
    (hℓ : ∀ n, 0 < ℓ n) (hℓ0 : Tendsto ℓ atTop (𝓝 0))
    (ha : ∀ n, 0 ≤ a n) (hh : 0 < h) (hhhalf : h < 1 / 2)
    (hmargin : M < r)
    (hcenter : ∀ᶠ n in atTop, ‖pack (ℓ n * a n) 0 (c n)‖ ≤ M) (hC : 0 ≤ C) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto
      (fun n => (ℓ (σ n)) ^ 2 * physicalMeridionalSize (meanVelocity u)
        (sample (ℓ (σ n)) ((ℓ (σ n)) ^ (2 * h)) (c (σ n)) (-1, (a (σ n), 0))))
      atTop (𝓝 0) := by
  have hc : ∀ᶠ n in atTop, |c n| ≤ M := hcenter.mono (fun _ hn => axial_center_le hn)
  rcases bounded_subsequence_or_receding a with ⟨κ, hκ, L, hL⟩ | hatop
  · obtain ⟨σ, hσ, hlim⟩ := CIVActualCompression.original_meridional_depletion_subsequence
      hu hp heq hdiv hE hε hbound (fun n => hℓ (κ n)) (hℓ0.comp hκ.tendsto_atTop)
      hh hhhalf hmargin (hκ.tendsto_atTop.eventually hc) hC (-1) (by norm_num)
    let B : ℝ := max L 1
    have hB : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
    have hmem (n : ℕ) : a (κ (σ n)) ∈ Icc 0 B :=
      ⟨ha _, (hL _).trans (le_max_left _ _)⟩
    have hnorm := hlim B hB
    have hdomain := CIVOriginalRescaling.eventually_sample_mem_cylinder
      (fun n => hℓ (κ n)) (hℓ0.comp hκ.tendsto_atTop) hh hhhalf hmargin
      (hκ.tendsto_atTop.eventually hc) (T := 1) (b := 1) (L := B) zero_lt_one
    have hcomponents (i : Fin 3) := component_contDiffOn (meanVelocity_contDiffOn_cylinder hu) i
    have hev : ∀ᶠ n in atTop,
        CIVActualCompression.normalizedMeridionalSize (meanVelocity u)
          (ℓ (κ (σ n))) ((ℓ (κ (σ n))) ^ (2 * h)) (c (κ (σ n))) (-1) (a (κ (σ n))) =
        (ℓ (κ (σ n))) ^ 2 * physicalMeridionalSize (meanVelocity u)
          (sample (ℓ (κ (σ n))) ((ℓ (κ (σ n))) ^ (2 * h))
            (c (κ (σ n))) (-1, (a (κ (σ n)), 0))) := by
      filter_upwards [hσ.tendsto_atTop.eventually hdomain] with n hn
      have hs := hn (-1) (by simp) (a (κ (σ n)), 0) ⟨hmem n, by simp [hB.le]⟩
      have hd (i : Fin 3) : DifferentiableAt ℝ (component (meanVelocity u) i)
          (sample (ℓ (κ (σ n))) ((ℓ (κ (σ n))) ^ (2 * h))
            (c (κ (σ n))) (-1, (a (κ (σ n)), 0))) :=
        ((hcomponents i).contDiffAt
          ((meridianDomain_isOpen _ _ _).mem_nhds hs)).differentiableAt (by simp)
      exact CIVActualCompression.normalizedMeridionalSize_eq_scaled
        (Real.rpow_pos_of_pos (hℓ _) (2 * h)).ne' (hd 0) (hd 2)
    refine ⟨κ ∘ σ, hκ.comp hσ, ?_⟩
    apply Metric.tendsto_nhds.mpr
    intro η hη
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hnorm η hη, hev] with n hn he
    have hh := hn (a (κ (σ n))) (hmem n)
    rw [he] at hh
    simpa only [Function.comp_apply, dist_comm] using hh
  · obtain ⟨σ, hσ, hlim⟩ :=
      CIVActualRecedingDepletion.original_receding_meridional_depletion_subsequence
        hu hp heq hdiv hE hε hbound hℓ hℓ0 hatop hh hhhalf hmargin hcenter hC (by norm_num : (-1 : ℝ) < 0)
    refine ⟨σ, hσ, ?_⟩
    have hz : (0 : Plane) ∈ window 1 := by
      change ((-1 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1) ∧ ((-1 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1)
      norm_num
    have he := (hlim 1 zero_lt_one).tendsto_at hz
    simpa only [Prod.add_def, zero_add, add_zero, Prod.fst, Prod.snd] using he

end Mettapedia.FluidDynamics.NavierStokes.CIVMeridionalPointLimits
