import MettapediaNS.CIVActualRecedingComparison
import MettapediaNS.CIVRecedingPhysicalObservers

/-!
# Actual original-fluid receding meridional depletion

The original unforced fluid supplies one scalar-vanishing subsequence,
all prelimit C2 prices and its true cylindrical incompressibility.
Quantitative rigidity pays the four meridional compression quantities
uniformly on every fixed translated rectangle. The final observer is
ell squared times the original angular mean's physical quantities.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVActualRecedingDepletion

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.ProblemStatement
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint)
open _root_.NavierStokes.AxisymmetricResidual (pack)
open CIVCirculation CIVComponentRescaling CIVPartialDiffusion CIVAngularEquation CIVAngularSmooth
open CIVRecedingGeometry CIVRecedingActual CIVRecedingPrices CIVRecedingDivergence
open CIVRecedingDriftCompactness CIVRecedingCompressionLimit CIVRecedingPhysicalObservers
open CIVActualScalarLipschitz
open scoped Topology ContDiff

/-- The SAME original local unforced source gives uniform smallness
of all four physical meridional observers on one strict subsequence.
No separate velocity limit, vanishing derivative row or local-regularity
hypothesis is assumed. -/
theorem original_receding_meridional_depletion_subsequence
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
    (ha : Tendsto a atTop atTop) (hh : 0 < h) (hhhalf : h < 1 / 2)
    (hmargin : M < r)
    (hcenter : ∀ᶠ n in atTop, ‖pack (ℓ n * a n) 0 (c n)‖ ≤ M) (hC : 0 ≤ C)
    {T : ℝ} (hT : T < 0) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ L : ℝ, 0 < L → TendstoUniformlyOn
      (fun n x => (ℓ (σ n)) ^ 2 * physicalMeridionalSize (meanVelocity u)
        (sample (ℓ (σ n)) ((ℓ (σ n)) ^ (2 * h)) (c (σ n))
          ((T, x) + (0, (a (σ n), 0))))) (fun _ => 0) atTop (window L) := by
  obtain ⟨G, hG, hsource, σ, hσ, hlim⟩ :=
    CIVActualRecedingComparison.original_receding_scalar_vanishes
      hu hp heq hdiv hE hε hbound hℓ hℓ0 ha hh hhhalf hmargin hcenter hC hT
  let δ : ℕ → ℝ := fun n => (ℓ n) ^ (2 * h)
  let V : ℕ → Profile := fun n => translatedComponent (G (σ n))
    (ℓ (σ n)) (δ (σ n)) (a (σ n)) (c (σ n)) 0
  let W : ℕ → Profile := fun n => translatedComponent (G (σ n))
    (ℓ (σ n)) (δ (σ n)) (a (σ n)) (c (σ n)) 2
  let K := jetConstant C (-T)
  have hb : 0 < -T := neg_pos.mpr hT
  have hK : 0 ≤ K := jetConstant_nonneg hC hb
  have hs (L : ℝ) : ∀ᶠ n in atTop, ∀ x ∈ window L,
      SampleData u (G (σ n)) (ℓ (σ n)) ((ℓ (σ n)) ^ (2 * h))
        (a (σ n)) (c (σ n)) r C h (-T) ε T x := by
    filter_upwards [hσ.tendsto_atTop.eventually (hsource (-T) L (-T) hb)] with n hn x hx
    exact hn T (by simp) x hx
  have hV (n : ℕ) : ContDiff ℝ ∞ (V n) := translatedComponent_smooth (hG (σ n)) _ _ _ _ _
  have hW (n : ℕ) : ContDiff ℝ ∞ (W n) := translatedComponent_smooth (hG (σ n)) _ _ _ _ _
  have hj : ∀ L : ℝ, 0 < L → ∀ᶠ n in atTop, ∀ x ∈ window L,
      |V n (T, x)| ≤ K ∧ |directional (spaceDirection 1) (V n) (T, x)| ≤ K ∧
      |directional (spaceDirection 1) (directional (spaceDirection 1) (W n)) (T, x)| ≤ K := by
    intro L _hL
    filter_upwards [hs L] with n hn x hx
    have hv := component_jet_of_source (hℓ (σ n)) (hn x hx) 0
    have hw := component_jet_of_source (hℓ (σ n)) (hn x hx) 2
    exact ⟨hv.1, hv.2.1 1, hw.2.2 1 1⟩
  have hd : ∀ L : ℝ, 0 < L → ∀ᶠ n in atTop, ∀ x ∈ window L,
      directional (spaceDirection 0) (V n) (T, x) +
        directional (spaceDirection 1) (W n) (T, x) = -V n (T, x) / (x.1 + a (σ n)) := by
    intro L _hL
    filter_upwards [hs L] with n hn x hx
    simpa only [traceObservation, observation, physicalComponent, Fin.reduceEq,
      ite_true, ite_false, V, W, δ] using trace_eq_of_source (hG (σ n)) (hℓ (σ n)) (hn x hx)
  have hq : ∀ L ε : ℝ, 0 < L → 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ window L,
      |CIVRawPotentialVorticity.numerator (δ (σ n)) (V n) (W n) (T, x)| ≤ ε := by
    intro L ε _hL hε
    have hprice := eventually_scalar_window_bound (Q := fun n => actualScalar (G (σ n))
      (ℓ (σ n)) (δ (σ n)) (a (σ n)) (c (σ n))) hlim L hε
    filter_upwards [hs L, hprice] with n hn hp x hx
    have he := actualScalar_curl_germ (p := (T, x)) (hG (σ n))
      (ℓ (σ n)) (δ (σ n)) (a (σ n)) (c (σ n)) (hn x hx).positive_radius.ne'
    simpa only [he.eq_of_nhds, V, W] using hp x hx
  have hδ := (CIVOriginalRescaling.anisotropic_scales_tendsto_zero hℓ hℓ0 hh hhhalf).1
  have hfull := meridionalSize_tendsto_uniformly_zero hV hW
    (hδ.comp hσ.tendsto_atTop) (ha.comp hσ.tendsto_atTop) hK hj hd hq
  refine ⟨σ, hσ, ?_⟩
  intro L hL
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hfull L hL) ε hε, hs L]
    with n hn hsn x hx
  have D := hsn x hx
  have hm : meanVelocity u =ᶠ[𝓝
      ((sample (ℓ (σ n)) (δ (σ n)) (c (σ n)) ((T, x) + (0, (a (σ n), 0)))).1,
        pack (sample (ℓ (σ n)) (δ (σ n)) (c (σ n)) ((T, x) + (0, (a (σ n), 0)))).2.1 0
          (sample (ℓ (σ n)) (δ (σ n)) (c (σ n)) ((T, x) + (0, (a (σ n), 0)))).2.2)]
        meanVelocity (G (σ n)) := by
    simpa only [sample, movingSample, physicalSample, Prod.add_def, Prod.fst, Prod.snd,
      zero_add, add_zero] using D.mean_germ
  have hid := normalizedMeridionalSize_eq_scaled (meanVelocity_contDiff (hG (σ n)))
    (c := c (σ n)) (p := (T, x)) (hℓ (σ n)).ne'
    (Real.rpow_pos_of_pos (hℓ (σ n)) (2 * h)).ne'
    D.positive_radius.ne'
  have he : (ℓ (σ n)) ^ 2 * physicalMeridionalSize (meanVelocity u)
      (sample (ℓ (σ n)) (δ (σ n)) (c (σ n)) ((T, x) + (0, (a (σ n), 0)))) =
      meridionalSize (V n) (W n) (δ (σ n)) (a (σ n)) (T, x) := by
    rw [physicalMeridionalSize_congr hm, ← hid]
    rfl
  change dist 0 ((ℓ (σ n)) ^ 2 * physicalMeridionalSize (meanVelocity u)
    (sample (ℓ (σ n)) (δ (σ n)) (c (σ n)) ((T, x) + (0, (a (σ n), 0))))) < ε
  rw [he]
  exact hn x hx

end Mettapedia.FluidDynamics.NavierStokes.CIVActualRecedingDepletion
