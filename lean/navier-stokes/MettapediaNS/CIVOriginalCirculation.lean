import MettapediaNS.CIVActualCirculationLimit
import MettapediaNS.CIVPrelimitComponentBounds

/-!
# Circulation decay from the original unforced fluid

The original local velocity, pressure, full CIV component bounds and
essential weighted C1 defect construct every input of the circulation
comparison. One family supplies the mean, pressure and internal force.
The conclusion is about observations of the original mean itself.
No smooth radial-energy profiles or independent force histories are
assumed. This is a circulation statement, not a regularity conclusion.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVOriginalCirculation

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.ProblemStatement
open _root_.NavierStokes.AxisymmetricFields (ProfilePoint)
open _root_.NavierStokes.AxisymmetricResidual (pack)
open CIVAngularEquation CIVAngularSmooth CIVComponentRescaling CIVMeridianProfiles
open CIVCirculation CIVCirculationComparison CIVPrelimitExtensions CIVPrelimitPressure
open CIVPrelimitComponentBounds CIVRawCirculationRescaling CIVActualCirculationLimit
open scoped Topology ContDiff

/-- The actual original mean has vanishing normalized circulation
along every admissible anisotropic zoom. The weighted defect is the
original essential sum with its spatial operator norm. -/
theorem original_mean_circulation_tendsto_zero {u : VelocityField} {p : PressureField}
    {ℓ c : ℕ → ℝ} {r M C h ε b : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r))
    (hp : ∀ s ∈ Ioo (-(r ^ 2)) 0,
      ContDiffOn ℝ 1 (fun y : Space => p (s, y)) (ball (0 : Space) r))
    (heq : ∀ s ∈ Ioo (-(r ^ 2)) 0, ∀ y ∈ ball (0 : Space) r,
      navierStokesResidual u p s y = 0)
    (hE : ∀ᵐ q ∂volume.restrict (CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r),
      weightedDefect u q ≤ ε) (hε : 0 ≤ ε)
    (hbound : ∀ q : ProfilePoint,
      (q.1, pack q.2.1 0 q.2.2) ∈ CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r →
      0 ≤ q.2.1 → ∀ i : Fin 3,
      |component (meanVelocity u) i q| ≤ C * (-q.1) ^ (-componentWeight h i) ∧
      (∀ j : Fin 2, |CIVPartialDiffusion.directional (spaceDirection j) (component (meanVelocity u) i) q| ≤
        C * (-q.1) ^ (-(componentWeight h i + spaceWeight h j / 2))) ∧
      (∀ j k : Fin 2, |CIVPartialDiffusion.directional (spaceDirection j)
        (CIVPartialDiffusion.directional (spaceDirection k) (component (meanVelocity u) i)) q| ≤
        C * (-q.1) ^ (-(componentWeight h i + spaceWeight h j / 2 + spaceWeight h k / 2))))
    (hℓ : ∀ n, 0 < ℓ n) (hℓ0 : Tendsto ℓ atTop (𝓝 0))
    (hh : 0 < h) (hhhalf : h < 1 / 2) (hmargin : M < r)
    (hc : ∀ᶠ n in atTop, |c n| ≤ M) (hC : 0 ≤ C) (hb : 0 < b)
    (t : ℝ) (ht : t ≤ -b) (x : Plane) (hx : 0 ≤ x.1) :
    Tendsto (fun n => normalizedCirculation (meanVelocity u)
      (ℓ n) ((ℓ n) ^ (2 * h)) (c n) (t, x)) atTop (𝓝 0) := by
  let δ : ℕ → ℝ := fun n => (ℓ n) ^ (2 * h)
  have hδ : ∀ n, 0 < δ n := fun n => Real.rpow_pos_of_pos (hℓ n) _
  have hscale := CIVOriginalRescaling.anisotropic_scales_tendsto_zero hℓ hℓ0 hh hhhalf
  have hδ0 : Tendsto δ atTop (𝓝 0) := hscale.1
  have hμ0 : Tendsto (fun n => ℓ n / δ n) atTop (𝓝 0) := hscale.2
  obtain ⟨G, Ω, hdata, hcover⟩ := exists_exhausting_extensions hu hℓ hℓ0 hμ0 hmargin hc
  have hmatch : ∀ T L a : ℝ, 0 < a → ∀ᶠ n in atTop,
      ∀ s ∈ Icc (-T) (-a), ∀ y ∈ box L,
      meanVelocity u =ᶠ[𝓝 ((ℓ n) ^ 2 * s, physicalSample (ℓ n) (δ n) (c n) y)] meanVelocity (G n) := by
    intro T L a ha
    filter_upwards [hcover T L a ha] with n hn s hs y hy
    exact (mean_force_germs_of_extension (hdata n).2.1 (hdata n).2.2.2.1
      (hdata n).2.2.2.2.1 (hn s hs y hy)).2.1
  have hvalues : ∀ T L a : ℝ, 0 < a → ∀ᶠ n in atTop,
      ∀ s ∈ Icc (-T) (-a), ∀ y ∈ box L, ∀ i : Fin 3,
        |scaled (ℓ n) (δ n) (c n) (if i = 0 then ℓ n else ℓ n * δ n)
          (component (meanVelocity (G n)) i) (s, y)| ≤ C * (-s) ^ (-componentWeight h i) := by
    intro T L a ha
    filter_upwards [component_bounds_of_actual_mean_germs hu hbound hℓ hℓ0 hh hhhalf hmargin hc hmatch
      T L a ha] with n hn s hs y hy i
    have hv := (hn s hs y hy i).1
    rw [component_amplitude (hℓ n) h i] at hv
    exact hv
  have hpressure := pressure_fields_of_actual_extensions hp heq hdata hℓ hℓ0 hμ0 hmargin hc
  have hfields : ∀ T L : ℝ, 0 < L → ∀ᶠ n in atTop, ∀ s ∈ Icc (-T) (-b), ∀ y ∈ box L,
      navierStokesResidual (meanVelocity (G n))
        (meanPressure (CIVPressureGauge.canonicalPressure (G n)))
        ((ℓ n) ^ 2 * s) (physicalSample (ℓ n) (δ n) (c n) y) =
          internalForce (G n) ((ℓ n) ^ 2 * s, physicalSample (ℓ n) (δ n) (c n) y) ∧
      (ℓ n) ^ 3 * ‖internalForce (G n)
        ((ℓ n) ^ 2 * s, physicalSample (ℓ n) (δ n) (c n) y)‖ ≤ ε ^ 2 / (b * Real.sqrt b) := by
    intro T L _
    have horig := CIVOriginalRescaling.eventually_mean_equation_and_force_bound
      (u := u) (p := p) (ℓ := ℓ) (δ := δ) (c := c) (r := r) (M := M)
      (hu.of_le (by simp)) hp heq hE hε hℓ hℓ0 hμ0 hmargin hc (T := T) (L := L) hb
    filter_upwards [hpressure.2 T L b hb, horig, hcover T L b hb] with n hnP hnO hnΩ s hs y hy
    have hg := mean_force_germs_of_extension (hdata n).2.1 (hdata n).2.2.2.1
      (hdata n).2.2.2.2.1 (hnΩ s hs y hy)
    have hprice := (hnO s hs y hy).2.2
    change (ℓ n) ^ 3 * ‖internalForce u
      ((ℓ n) ^ 2 * s, physicalSample (ℓ n) (δ n) (c n) y)‖ ≤ _ at hprice
    rw [hg.2.2.eq_of_nhds] at hprice
    exact ⟨(hnP s hs y hy).2.2.2.eq_of_nhds, hprice⟩
  have hlim := circulation_tendsto_zero_of_actual_mean (fun n => (hdata n).1) ℓ δ c hℓ hδ hδ0
    C h (ε ^ 2 / (b * Real.sqrt b)) b hC hh hb hvalues hfields t ht x hx
  let L := |x.1| + |x.2| + 1
  have hxb : x ∈ box L := by
    have hR := le_abs_self x.1
    have hZ := abs_le.mp (le_refl |x.2|)
    exact ⟨⟨hx, by dsimp [L]; linarith [abs_nonneg x.2]⟩,
      ⟨by dsimp [L]; linarith [abs_nonneg x.1], by dsimp [L]; linarith [abs_nonneg x.1]⟩⟩
  have htbox : t ∈ Icc (-(-t)) (-b) := ⟨by linarith, ht⟩
  have hequal : (fun n => normalizedCirculation (meanVelocity u) (ℓ n) (δ n) (c n) (t, x))
      =ᶠ[atTop] (fun n => normalizedCirculation (meanVelocity (G n)) (ℓ n) (δ n) (c n) (t, x)) := by
    filter_upwards [hcover (-t) L b hb] with n hn
    have hg := mean_force_germs_of_extension (hdata n).2.1 (hdata n).2.2.2.1
      (hdata n).2.2.2.2.1 (hn t htbox x hxb)
    simp only [normalizedCirculation_eq, scaled_component_eq]
    rw [hg.2.1.eq_of_nhds]
  exact (tendsto_congr' hequal).mpr hlim

end Mettapedia.FluidDynamics.NavierStokes.CIVOriginalCirculation
