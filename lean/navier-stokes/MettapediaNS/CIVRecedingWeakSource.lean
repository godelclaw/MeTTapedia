import MettapediaNS.CIVRecedingWeakPrices

/-!
# The receding-axis weak source of one original unforced fluid

The moving agreement domains, full component C2 bounds and compact-test
prices are derived together. One family of smooth representatives serves
all fixed compact cylinders. After those cylinders and tests are fixed,
its principal partially diffusive weak residual tends to zero. No scalar
PDE or independently prescribed force is an input of the producer.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVRecedingWeakSource

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.ProblemStatement
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint)
open _root_.NavierStokes.AxisymmetricResidual (pack)
open CIVCirculation CIVComponentRescaling CIVPartialDiffusion CIVAngularEquation CIVAngularSmooth
open CIVRecedingGeometry CIVRecedingActual CIVRecedingPrices CIVRecedingWeakPrices
open CIVActualScalarLipschitz
open scoped Topology ContDiff

/-- The original local unforced equation supplies both the tested
prelimit equation and a vanishing bound for its complete weak error.
The prefix is uniform over tests in each fixed compact cylinder. -/
theorem exists_actual_receding_weak_source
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
    (hcenter : ∀ᶠ n in atTop, ‖pack (ℓ n * a n) 0 (c n)‖ ≤ M) (hC : 0 ≤ C) :
    ∃ G : ℕ → VelocityField, (∀ n, ContDiff ℝ ∞ (G n)) ∧
      (∀ T L b : ℝ, 0 < b → ∀ᶠ n in atTop,
        (∀ t ∈ Icc (-T) (-b), ∀ x ∈ window L,
          SampleData u (G n) (ℓ n) ((ℓ n) ^ (2 * h)) (a n) (c n) r C h b ε t x ∧
          |actualScalar (G n) (ℓ n) ((ℓ n) ^ (2 * h)) (a n) (c n) (t, x)| ≤ 2 * jetConstant C b ∧
          ∀ j : Fin 2, |directional (spaceDirection j)
            (actualScalar (G n) (ℓ n) ((ℓ n) ^ (2 * h)) (a n) (c n)) (t, x)| ≤ 2 * jetConstant C b) ∧
        (∀ φ : Profile, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          tsupport φ ⊆ Icc (-T) (-b) ×ˢ window L →
          |∫ z, principalIntegrand (G n) (ℓ n) ((ℓ n) ^ (2 * h)) (a n) (c n) φ z| ≤
            testPrice ((ℓ n) ^ (2 * h)) (a n) C b ε L φ)) ∧
      (∀ T L b : ℝ, 0 < b → ∀ φ : Profile,
        ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Icc (-T) (-b) ×ˢ window L →
        Tendsto (fun n => ∫ z,
          principalIntegrand (G n) (ℓ n) ((ℓ n) ^ (2 * h)) (a n) (c n) φ z) atTop (𝓝 0)) := by
  obtain ⟨G, hG, hsource⟩ := exists_actual_receding_source hu hp heq hdiv hE hε hbound
    hℓ hℓ0 ha hh hhhalf hmargin hcenter hC
  have hδ0 := (CIVOriginalRescaling.anisotropic_scales_tendsto_zero hℓ hℓ0 hh hhhalf).1
  have hd2 : Tendsto (fun n => ((ℓ n) ^ (2 * h)) ^ 2) atTop (𝓝 0) := by
    simpa using hδ0.pow 2
  have hsmall : ∀ᶠ n in atTop, ((ℓ n) ^ (2 * h)) ^ 2 ≤ 1 :=
    (hd2.eventually (gt_mem_nhds zero_lt_one)).mono (fun _ hn => hn.le)
  have hpriced : ∀ T L b : ℝ, 0 < b → ∀ᶠ n in atTop,
      (∀ t ∈ Icc (-T) (-b), ∀ x ∈ window L,
        SampleData u (G n) (ℓ n) ((ℓ n) ^ (2 * h)) (a n) (c n) r C h b ε t x ∧
        |actualScalar (G n) (ℓ n) ((ℓ n) ^ (2 * h)) (a n) (c n) (t, x)| ≤ 2 * jetConstant C b ∧
        ∀ j : Fin 2, |directional (spaceDirection j)
          (actualScalar (G n) (ℓ n) ((ℓ n) ^ (2 * h)) (a n) (c n)) (t, x)| ≤ 2 * jetConstant C b) ∧
      (∀ φ : Profile, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ Icc (-T) (-b) ×ˢ window L →
        |∫ z, principalIntegrand (G n) (ℓ n) ((ℓ n) ^ (2 * h)) (a n) (c n) φ z| ≤
          testPrice ((ℓ n) ^ (2 * h)) (a n) C b ε L φ) := by
    intro T L b hb
    filter_upwards [hsource T L b hb, hsmall, ha.eventually (eventually_gt_atTop L)]
      with n hn hδ hL
    refine ⟨?_, ?_⟩
    · intro t ht x hx
      exact ⟨hn.1 t ht x hx, scalar_first_jet_of_source (hG n) (hℓ n) hδ (hn.1 t ht x hx)⟩
    · intro φ hφ hc hs
      exact principal_pairing_price_of_source (hG n) (hℓ n) hδ hL hφ hc
        (fun p hp => ⟨(hs hp).2, hn.1 p.1 (hs hp).1 p.2 (hs hp).2⟩) (hn.2 φ hφ hc hs)
  refine ⟨G, hG, hpriced, ?_⟩
  intro T L b hb φ hφ hc hs
  have hbound : ∀ᶠ n in atTop,
      ‖∫ z, principalIntegrand (G n) (ℓ n) ((ℓ n) ^ (2 * h)) (a n) (c n) φ z‖ ≤
        testPrice ((ℓ n) ^ (2 * h)) (a n) C b ε L φ :=
    (hpriced T L b hb).mono (fun n hn => by
      simpa only [Real.norm_eq_abs] using hn.2 φ hφ hc hs)
  exact squeeze_zero_norm' hbound (testPrice_tendsto_zero hδ0 ha C b ε L φ)

end Mettapedia.FluidDynamics.NavierStokes.CIVRecedingWeakSource
