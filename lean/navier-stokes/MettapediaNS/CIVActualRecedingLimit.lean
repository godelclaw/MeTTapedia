import MettapediaNS.CIVRecedingScalarEquation

/-!
# The joint receding scalar equation from the original unforced fluid

One original-fluid representative family supplies a single compact
scalar limit, the two actual drift components, their four derivative
rows and their joint products. The limiting drift is divergence free;
the scalar has radial diffusion and spatially uniform remote-past decay.
Comparison and reconstruction of meridional depletion are subsequent
obligations. No ancient Navier--Stokes momentum equation is asserted.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVActualRecedingLimit

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.ProblemStatement
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint)
open _root_.NavierStokes.AxisymmetricResidual (pack)
open CIVCirculation CIVComponentRescaling CIVPartialDiffusion CIVAngularEquation CIVAngularSmooth
open CIVRecedingGeometry CIVRecedingActual CIVRecedingWeakPrices CIVRecedingScalarCompactness
open CIVRecedingScalarDecay CIVRecedingDriftCompactness CIVRecedingJointLimits
open CIVRecedingDivergence CIVRecedingScalarEquation CIVActualScalarLipschitz
open scoped Topology ContDiff

/-- The original hypotheses provide all fields, rows and limiting
identities on the same subsequence. No compatible drift, derivative
matrix, scalar equation or force estimate is supplied independently. -/
theorem original_receding_joint_limit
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
      ∃ q : C(AncientDomain T, ℝ), ∃ v : Observation → Profile, ∃ σ : ℕ → ℕ,
        StrictMono σ ∧
        (∀ K, IsCompact K → TendstoUniformlyOn
          (fun n z => actualScalar (G (σ n)) (ℓ (σ n)) ((ℓ (σ n)) ^ (2 * h))
            (a (σ n)) (c (σ n)) z.1) q atTop K) ∧
        (∀ z : AncientDomain T, |q z| ≤ coefficientBound C h (-z.1.1)) ∧
        (∀ e > 0, ∃ S : ℝ, S < T ∧ ∀ z : AncientDomain T, z.1.1 ≤ S → |q z| ≤ e) ∧
        (∀ i, Measurable (v i)) ∧
        (∀ k i, MemLp (v i) 2 (volume.restrict (cylinder T k))) ∧
        (∀ k i, ∀ᵐ z ∂volume.restrict (cylinder T k), |v i z| ≤ jetConstant C (-T)) ∧
        (∀ k i w, MemLp w 2 (volume.restrict (cylinder T k)) →
          Tendsto (fun n => ∫ z in cylinder T k,
            observation (G (σ n)) (ℓ (σ n)) ((ℓ (σ n)) ^ (2 * h)) (a (σ n)) (c (σ n)) i z * w z)
            atTop (𝓝 (∫ z in cylinder T k, v i z * w z))) ∧
        (∀ k i j (φ : Profile), ContDiff ℝ ∞ φ → HasCompactSupport φ →
          tsupport φ ⊆ cylinder T k →
          (∫ z in cylinder T k, v (i, none) z * directional (spaceDirection j) φ z) =
            -(∫ z in cylinder T k, v (i, some j) z * φ z)) ∧
        (∀ k, ∀ᵐ z ∂volume.restrict (cylinder T k), v (0, some 0) z + v (1, some 1) z = 0) ∧
        (∀ k (φ : Profile), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ cylinder T k →
          (∫ z in cylinder T k, v (0, none) z * directional (spaceDirection 0) φ z) +
            (∫ z in cylinder T k, v (1, none) z * directional (spaceDirection 1) φ z) = 0) ∧
        ∀ k (φ : Profile), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ cylinder T k →
          scalarPairing (CIVRecedingScalarProducts.timeExtension q)
            (v (0, none)) (v (1, none)) φ (cylinder T k) = 0 := by
  obtain ⟨G, hG, hsource, q, τ, hτ, hlim, hq, hpast, hres⟩ :=
    CIVActualRecedingCompactness.original_receding_scalar_compactness
      hu hp heq hdiv hE hε hbound hℓ hℓ0 ha hh hhhalf hmargin hcenter hC hT
  have hδ0 := (CIVOriginalRescaling.anisotropic_scales_tendsto_zero hℓ hℓ0 hh hhhalf).1
  have hd2 : Tendsto (fun n => ((ℓ n) ^ (2 * h)) ^ 2) atTop (𝓝 0) := by simpa using hδ0.pow 2
  have hsmall : ∀ᶠ n in atTop, ((ℓ n) ^ (2 * h)) ^ 2 ≤ 1 :=
    (hd2.eventually (gt_mem_nhds zero_lt_one)).mono (fun _ hn => hn.le)
  obtain ⟨v, ρ, hρ, hvm, hmem, hvb, hw, hlim', hder, hprod⟩ :=
    exists_joint_refinement_of_actual_source hG hℓ hC hT hsmall hsource τ hτ hlim
  refine ⟨G, hG, hsource, q, v, (fun n => τ (ρ n)), hτ.comp hρ,
    hlim', hq, hpast, hvm, hmem, hvb, hw, hder, ?_, ?_, ?_⟩
  · intro k
    exact ae_trace_zero_of_actual_source hG hℓ ha hC hT hsource (hτ.comp hρ) k (hmem k) (hw k)
  · intro k φ hφ hc hs
    exact weak_divergence_of_joint_rows (hmem k)
      (ae_trace_zero_of_actual_source hG hℓ ha hC hT hsource (hτ.comp hρ) k (hmem k) (hw k))
      (hder k) hφ hc hs
  · intro k φ hφ hc hs
    apply equation_of_actual_residual hG hℓ hC hT hsmall hsource (hτ.comp hρ)
      hlim' k (hprod k) hφ hs
    have hs' : tsupport φ ⊆ Icc (-(((k : ℝ) + 1) - T)) (-(-T)) ×ˢ window ((k : ℝ) + 1) := by
      simpa only [neg_sub, neg_neg, cylinder] using hs
    exact (hres (((k : ℝ) + 1) - T) ((k : ℝ) + 1) (-T) (neg_pos.mpr hT) φ hφ hc hs').comp
      hρ.tendsto_atTop

end Mettapedia.FluidDynamics.NavierStokes.CIVActualRecedingLimit
