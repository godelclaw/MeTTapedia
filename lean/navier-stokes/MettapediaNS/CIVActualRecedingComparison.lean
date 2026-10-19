import MettapediaNS.CIVActualRecedingLimit
import MettapediaNS.CIVRecedingScalarVanishing

/-!
# Actual original-fluid receding scalar vanishing

The original local unforced fluid supplies every representative, common
scalar and drift limit, derivative row and tested equation. Sobolev
partial-diffusion comparison and the original uniform remote-past bound
force that same scalar to vanish, including its upper-time trace.
The actual translated numerators therefore converge to zero uniformly
on every compact subset of the retained ancient domain. Quantitative
meridional reconstruction and local regularity remain separate tasks.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVActualRecedingComparison

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.ProblemStatement
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint)
open _root_.NavierStokes.AxisymmetricResidual (pack)
open CIVCirculation CIVComponentRescaling CIVPartialDiffusion CIVAngularEquation CIVAngularSmooth
open CIVRecedingGeometry CIVRecedingActual CIVRecedingScalarCompactness CIVRecedingScalarProducts
open CIVRecedingDriftCompactness CIVRecedingJointLimits CIVActualScalarLipschitz
open CIVRecedingScalarVanishing
open scoped Topology ContDiff NNReal

/-- No comparison, vanishing limit, independently chosen drift or
matrix, scalar PDE, or extra decay hypothesis is assumed. The original
fluid supplies them all, on the same strict source subsequence. -/
theorem original_receding_scalar_vanishes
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
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
        ∀ K : Set (AncientDomain T), IsCompact K → TendstoUniformlyOn
          (fun n z => actualScalar (G (σ n)) (ℓ (σ n)) ((ℓ (σ n)) ^ (2 * h))
            (a (σ n)) (c (σ n)) z.1) (fun _ => 0) atTop K := by
  obtain ⟨G, hG, hsource, q, v, σ, hσ, hlim, _, hpast, hvm, _, hvb, _, hrow, htrace, _, heq⟩ :=
    CIVActualRecedingLimit.original_receding_joint_limit
      hu hp heq hdiv hE hε hbound hℓ hℓ0 ha hh hhhalf hmargin hcenter hC hT
  have hδ0 := (CIVOriginalRescaling.anisotropic_scales_tendsto_zero hℓ hℓ0 hh hhhalf).1
  have hd2 : Tendsto (fun n => ((ℓ n) ^ (2 * h)) ^ 2) atTop (𝓝 0) := by simpa using hδ0.pow 2
  have hsmall : ∀ᶠ n in atTop, ((ℓ n) ^ (2 * h)) ^ 2 ≤ 1 :=
    (hd2.eventually (gt_mem_nhds zero_lt_one)).mono (fun _ hn => hn.le)
  have hJ := jetConstant_nonneg hC (neg_pos.mpr hT)
  let B : ℝ≥0 := ⟨jetConstant C (-T), hJ⟩
  let Mq : ℝ≥0 := ⟨2 * jetConstant C (-T), by positivity⟩
  have hqb (k : ℕ) : ∀ᵐ z ∂volume.restrict (cylinder T k), |timeExtension q z| ≤ Mq :=
    ae_abs_le_timeExtension hσ hlim (cylinder_compact T k) (fun z hz => cylinder_time_le T k hz)
      Mq (eventual_scalar_bound hG hℓ hT hsmall hsource k)
  have hz := zero_of_joint_comparison_data q v hvm Mq B hqb hvb hrow htrace heq hpast
  refine ⟨G, hG, hsource, σ, hσ, ?_⟩
  intro K hK
  simpa only [show (q : AncientDomain T → ℝ) = (fun _ => 0) from funext hz] using hlim K hK

end Mettapedia.FluidDynamics.NavierStokes.CIVActualRecedingComparison
