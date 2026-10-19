import MettapediaNS.CIVRecedingScalarCompactness
import MettapediaNS.CIVRecedingScalarDecay
import MettapediaNS.CIVRecedingWeakSource

/-!
# Actual original-fluid receding scalar compactness

The physical local unforced equation supplies one smooth representative
family. Its translated numerator has one compact-uniform subsequence,
including the terminal time, and the complete weak residual vanishes
along that same subsequence. The same limit has uniform remote-past
decay from the original time weights. The drift and its products still require
compatible extraction before a limiting scalar PDE can be asserted.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVActualRecedingCompactness

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.ProblemStatement
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint)
open _root_.NavierStokes.AxisymmetricResidual (pack)
open CIVCirculation CIVComponentRescaling CIVPartialDiffusion CIVAngularEquation CIVAngularSmooth
open CIVRecedingGeometry CIVRecedingActual CIVRecedingWeakPrices CIVRecedingWeakSource
open CIVRecedingScalarCompactness
open CIVRecedingScalarDecay
open scoped Topology ContDiff

/-- No independent scalar equation, time regularity or velocity limit
is assumed. Original-fluid source data and the vanishing tested residual
are retained with the compact scalar subsequence. -/
theorem original_receding_scalar_compactness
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
    ∃ G : ℕ → VelocityField, (∀ n, ContDiff ℝ ∞ (G n)) ∧
      (∀ A L b : ℝ, 0 < b → ∀ᶠ n in atTop,
        ∀ t ∈ Icc (-A) (-b), ∀ x ∈ window L,
          SampleData u (G n) (ℓ n) ((ℓ n) ^ (2 * h)) (a n) (c n) r C h b ε t x) ∧
      ∃ q : C(AncientDomain T, ℝ), ∃ σ : ℕ → ℕ, StrictMono σ ∧
        (∀ K, IsCompact K → TendstoUniformlyOn
          (fun n z => actualScalar (G (σ n)) (ℓ (σ n)) ((ℓ (σ n)) ^ (2 * h))
            (a (σ n)) (c (σ n)) z.1) q atTop K) ∧
        (∀ z : AncientDomain T, |q z| ≤ coefficientBound C h (-z.1.1)) ∧
        (∀ e > 0, ∃ S : ℝ, S < T ∧ ∀ z : AncientDomain T, z.1.1 ≤ S → |q z| ≤ e) ∧
        (∀ A L b : ℝ, 0 < b → ∀ φ : Profile,
          ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Icc (-A) (-b) ×ˢ window L →
          Tendsto (fun n => ∫ z, principalIntegrand (G (σ n)) (ℓ (σ n))
            ((ℓ (σ n)) ^ (2 * h)) (a (σ n)) (c (σ n)) φ z) atTop (𝓝 0)) := by
  obtain ⟨G, hG, hdata, hres⟩ := exists_actual_receding_weak_source hu hp heq hdiv hE hε hbound
    hℓ hℓ0 ha hh hhhalf hmargin hcenter hC
  have hsource : ∀ A L b : ℝ, 0 < b → ∀ᶠ n in atTop,
      ∀ t ∈ Icc (-A) (-b), ∀ x ∈ window L,
        SampleData u (G n) (ℓ n) ((ℓ n) ^ (2 * h)) (a n) (c n) r C h b ε t x := by
    intro A L b hb
    filter_upwards [hdata A L b hb] with n hn t ht x hx
    exact (hn.1 t ht x hx).1
  obtain ⟨q, σ, hσ, hlim⟩ := exists_scalar_limit_of_actual_source
    hG hℓ hℓ0 ha hh hhhalf hC hT hsource
  have hδ0 := (CIVOriginalRescaling.anisotropic_scales_tendsto_zero hℓ hℓ0 hh hhhalf).1
  have hd2 : Tendsto (fun n => ((ℓ n) ^ (2 * h)) ^ 2) atTop (𝓝 0) := by simpa using hδ0.pow 2
  have hsmall : ∀ᶠ n in atTop, ((ℓ n) ^ (2 * h)) ^ 2 ≤ 1 :=
    (hd2.eventually (gt_mem_nhds zero_lt_one)).mono (fun _ hn => hn.le)
  have hq := bound_of_compact_limit hG hℓ hC hT hsmall hσ hlim hsource
  refine ⟨G, hG, hsource, q, σ, hσ, hlim, hq, uniform_past_smallness hh hhhalf hq, ?_⟩
  intro A L b hb φ hφ hc hs
  exact (hres A L b hb φ hφ hc hs).comp hσ.tendsto_atTop

end Mettapedia.FluidDynamics.NavierStokes.CIVActualRecedingCompactness
