import MettapediaNS.CIVRecedingEquation
import MettapediaNS.CIVLiftedWeakEquation
import Mathlib.MeasureTheory.Group.Measure

/-!
# The translated scalar equation in ordinary meridional measure

The genuine density fluxes contain the smooth potential, swirl and
internal force. Compact integration by parts moves every derivative to
the test. No uniform force derivative is assumed. The spatial measure
is two-dimensional Lebesgue measure, without the finite-axis radial lift.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVRecedingWeakEquation

open Set Filter Function MeasureTheory
open _root_.NavierStokes.ProblemStatement
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint)
open CIVCirculation CIVComponentRescaling CIVPartialDiffusion CIVRecedingEquation
open CIVAngularEquation CIVAngularSmooth CIVRawScalarSources CIVActualCurlForceLimit
open CIVRawCurlForce CIVRawPotentialVorticity CIVRawCirculationRescaling
open scoped Topology ContDiff

private abbrev dt : ProfilePoint := (1, (0, 0))
private abbrev dr : ProfilePoint := spaceDirection 0
private abbrev dz : ProfilePoint := spaceDirection 1

/-- The time-first meridional density equation has only these two
spatial fluxes. Axial diffusion retains its prelimit coefficient. -/
def weakDensityIntegrand (δ : ℝ) (Θ JR JZ φ : Profile) : Profile := fun p =>
  Θ p * (directional dt φ p + directional dr (directional dr φ) p +
    δ ^ 2 * directional dz (directional dz φ) p) +
    JR p * directional dr φ p + JZ p * directional dz φ p

/-- This identity uses ordinary product volume on time and the two
meridional coordinates. It needs no equation outside the test support. -/
theorem weak_density_identity {Θ JR JZ φ : Profile}
    (hΘ : ContDiff ℝ ∞ Θ) (hJR : ContDiff ℝ ∞ JR) (hJZ : ContDiff ℝ ∞ JZ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (δ : ℝ) :
    (∫ p, weakDensityIntegrand δ Θ JR JZ φ p) =
      -(∫ p, φ p * densityResidual δ Θ JR JZ p) := by
  let : (volume : Measure Plane).IsAddHaarMeasure := by
    change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
    infer_instance
  let : (volume : Measure ProfilePoint).IsAddHaarMeasure := by
    change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure Plane))
    infer_instance
  have hweight {f a : Profile} (hf : Continuous f) (ha : Continuous a)
      (hac : HasCompactSupport a) : Integrable (fun p => f p * a p) :=
    (hf.mul ha).integrable_of_hasCompactSupport hac.mul_left
  have hright {f : Profile} (hf : Continuous f) : Integrable (fun p => φ p * f p) :=
    (hφ.continuous.mul hf).integrable_of_hasCompactSupport hc.mul_right
  have iT := hweight hΘ.continuous (directional_smooth hφ dt).continuous (directional_compact hc dt)
  have iR := hweight hΘ.continuous (directional_smooth (directional_smooth hφ dr) dr).continuous
    (directional_compact (directional_compact hc dr) dr)
  have iZ := hweight hΘ.continuous (directional_smooth (directional_smooth hφ dz) dz).continuous
    (directional_compact (directional_compact hc dz) dz)
  have iJR := hweight hJR.continuous (directional_smooth hφ dr).continuous (directional_compact hc dr)
  have iJZ := hweight hJZ.continuous (directional_smooth hφ dz).continuous (directional_compact hc dz)
  have jT := hright (directional_smooth hΘ dt).continuous
  have jR := hright (directional_smooth hJR dr).continuous
  have jZ := hright (directional_smooth hJZ dz).continuous
  have jRR := hright (directional_smooth (directional_smooth hΘ dr) dr).continuous
  have jZZ := hright (directional_smooth (directional_smooth hΘ dz) dz).continuous
  have hl (p : ProfilePoint) : weakDensityIntegrand δ Θ JR JZ φ p =
      ((Θ p * directional dt φ p + Θ p * directional dr (directional dr φ) p) +
        δ ^ 2 * (Θ p * directional dz (directional dz φ) p)) +
        JR p * directional dr φ p + JZ p * directional dz φ p := by
    unfold weakDensityIntegrand
    ring
  simp_rw [hl]
  have hi0 := integral_add (((iT.add iR).add (iZ.const_mul (δ ^ 2))).add iJR) iJZ
  have hi1 := integral_add ((iT.add iR).add (iZ.const_mul (δ ^ 2))) iJR
  have hi2 := integral_add (iT.add iR) (iZ.const_mul (δ ^ 2))
  simp only [Pi.add_apply] at hi0 hi1 hi2
  rw [hi0, hi1, hi2, integral_add iT iR, integral_const_mul]
  rw [CIVLiftedWeakEquation.compact_ibp hφ hc hΘ,
    CIVLiftedWeakEquation.compact_second_ibp hφ hc hΘ,
    CIVLiftedWeakEquation.compact_second_ibp hφ hc hΘ,
    CIVLiftedWeakEquation.compact_ibp hφ hc hJR,
    CIVLiftedWeakEquation.compact_ibp hφ hc hJZ]
  have hr (p : ProfilePoint) : φ p * densityResidual δ Θ JR JZ p =
      ((φ p * directional dt Θ p + φ p * directional dr JR p) + φ p * directional dz JZ p) -
        φ p * directional dr (directional dr Θ) p -
        δ ^ 2 * (φ p * directional dz (directional dz Θ) p) := by
    unfold densityResidual
    ring
  simp_rw [hr]
  have hj0 := integral_sub (((jT.add jR).add jZ).sub jRR) (jZZ.const_mul (δ ^ 2))
  have hj1 := integral_sub ((jT.add jR).add jZ) jRR
  have hj2 := integral_add (jT.add jR) jZ
  simp only [Pi.add_apply, Pi.sub_apply] at hj0 hj1 hj2
  rw [hj0, hj1, hj2, integral_add jT jR, integral_const_mul]
  ring

theorem weak_equation_of_residual_on_support {Θ JR JZ φ : Profile}
    (hΘ : ContDiff ℝ ∞ Θ) (hJR : ContDiff ℝ ∞ JR) (hJZ : ContDiff ℝ ∞ JZ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (δ : ℝ)
    (heq : ∀ p ∈ tsupport φ, densityResidual δ Θ JR JZ p = 0) :
    (∫ p, weakDensityIntegrand δ Θ JR JZ φ p) = 0 := by
  rw [weak_density_identity hΘ hJR hJZ hφ hc]
  have hz : (∫ p, φ p * densityResidual δ Θ JR JZ p) = 0 := by
    apply integral_eq_zero_of_ae
    exact Eventually.of_forall fun p => by
      change φ p * densityResidual δ Θ JR JZ p = 0
      by_cases hp : p ∈ tsupport φ
      · rw [heq p hp, mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport hp, zero_mul]
  rw [hz, neg_zero]

/-- The translated weak identity comes from the same actual mean and
the same internal Reynolds force. No scalar evolution is a premise. -/
theorem actual_translated_weak_equation {g : VelocityField} (hg : ContDiff ℝ ∞ g)
    {ℓ δ c : ℝ} (hℓ : ℓ ≠ 0) (hδ : δ ≠ 0) (a : ℝ)
    {φ : Profile} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hR : ∀ p ∈ tsupport φ, (p + (0, (a, 0))).2.1 ≠ 0)
    (hdiv : ∀ p ∈ tsupport φ, spatialDivergence (meanVelocity g)
      (ℓ ^ 2 * (p + (0, (a, 0))).1) (physicalSample ℓ δ c (p + (0, (a, 0))).2) = 0)
    (hforce : ∀ p ∈ tsupport φ,
      (fun y => navierStokesResidual (meanVelocity g)
        (meanPressure (CIVPressureGauge.canonicalPressure g)) (ℓ ^ 2 * (p + (0, (a, 0))).1) y)
        =ᶠ[𝓝 (physicalSample ℓ δ c (p + (0, (a, 0))).2)]
          (fun y => internalForce g (ℓ ^ 2 * (p + (0, (a, 0))).1, y))) :
    let v := meanVelocity g
    let V := scaled ℓ δ c ℓ (component v 0)
    let W := scaled ℓ δ c (ℓ * δ) (component v 2)
    let Q := normalizedPotential v ℓ δ c
    let A := swirlCoefficient v ℓ δ c
    let B := radialForce (internalForce g) ℓ δ c
    let U := axialForce (internalForce g) ℓ δ c
    (∫ p, weakDensityIntegrand δ (translate a (radiusProduct Q))
      (translate a (radialFlux V Q U)) (translate a (axialFlux δ W A B Q)) φ p) = 0 := by
  dsimp only
  have hv := meanVelocity_contDiff hg
  have hrot : ∀ x : SpaceTime, ∀ θ, meanVelocity g (x.1, SwirlBudget.rot θ x.2) =
      SwirlBudget.rot θ (meanVelocity g x) := by
    intro x θ
    exact AveragedSwirl.meanVel_rot (hg.continuous.comp (continuous_const.prodMk continuous_id)) θ x.2
  have hF := internalForce_smooth hg
  have hFr := internalForce_equivariant hg
  have hQ := normalizedPotential_smooth hv hrot ℓ δ c
  have hΘ := radiusProduct_smooth hQ
  have hJR := radialFlux_smooth
    (U := axialForce (internalForce g) ℓ δ c)
    (scaled_smooth (CIVMeridianProfiles.component_smooth hv 0) ℓ δ c ℓ) hQ
    (scaled_smooth (CIVMeridianProfiles.component_smooth hF 2) ℓ δ c (ℓ ^ 3 * δ))
  have hJZ := axialFlux_smooth
    (A := swirlCoefficient (meanVelocity g) ℓ δ c)
    (B := radialForce (internalForce g) ℓ δ c)
    (Q := normalizedPotential (meanVelocity g) ℓ δ c) δ
    (scaled_smooth (CIVMeridianProfiles.component_smooth hv 2) ℓ δ c (ℓ * δ))
    (swirlCoefficient_smooth hv hrot hℓ)
    (scaled_smooth (CIVActualPotentialEquation.radialCoefficient_smooth hF hFr) ℓ δ c (ℓ ^ 4)) hQ
  apply weak_equation_of_residual_on_support (translate_smooth hΘ a)
    (translate_smooth hJR a) (translate_smooth hJZ a) hφ hc δ
  intro p hp
  rw [densityResidual_translate hΘ hJR hJZ]
  exact actual_mean_density_equation (p := p + (0, (a, 0)))
    hg hℓ hδ (hR p hp) (hdiv p hp) (hforce p hp)

end Mettapedia.FluidDynamics.NavierStokes.CIVRecedingWeakEquation
