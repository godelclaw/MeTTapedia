import MettapediaNS.CIVRawLiftEquation

/-!
# Tested lifted equation for one actual angular mean

The scalar, both drift components, swirl, pressure and internal force all
come from the same smooth velocity representative. Local momentum germs
and physical incompressibility supply the complete equation on arbitrary
off-axis compact tests. No independent scalar evolution, global smooth
radial-energy profile, or uniform force-derivative estimate is a premise.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVActualMeanWeakEquation

open Set Filter Function MeasureTheory
open _root_.NavierStokes.ProblemStatement
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint)
open _root_.NavierStokes.SpatialCurl
open CIVCirculation CIVPotentialLift CIVComponentRescaling CIVRawCirculationRescaling
open CIVRawPotentialVorticity CIVRawScalarSources CIVActualPotentialEquation CIVRawPotentialRescaling
open CIVRawLiftEquation CIVActualMeridianMomentum CIVAngularEquation CIVAngularSmooth
open scoped Topology ContDiff

/-- Minus the normalized radial velocity divided by its raw radius.
The axis value is the actual derivative supplied by axisQuotient. -/
def normalizedRadial (v : VelocityField) (ℓ δ c : ℝ) : Profile :=
  scaled ℓ δ c (-(ℓ ^ 2)) (radialCoefficient v)

def normalizedAxial (v : VelocityField) (ℓ δ c : ℝ) : Profile :=
  scaled ℓ δ c (ℓ * δ) (component v 2)

theorem normalizedRadial_smooth {v : VelocityField} (hv : ContDiff ℝ ∞ v)
    (hrot : ∀ p : SpaceTime, ∀ θ, v (p.1, SwirlBudget.rot θ p.2) = SwirlBudget.rot θ (v p))
    (ℓ δ c : ℝ) : ContDiff ℝ ∞ (normalizedRadial v ℓ δ c) :=
  scaled_smooth (radialCoefficient_smooth hv hrot) _ _ _ _

theorem normalizedAxial_smooth {v : VelocityField} (hv : ContDiff ℝ ∞ v)
    (ℓ δ c : ℝ) : ContDiff ℝ ∞ (normalizedAxial v ℓ δ c) :=
  scaled_smooth (CIVMeridianProfiles.component_smooth hv 2) _ _ _ _

/-- Reconstruction keeps the same velocity, including its axis trace. -/
theorem normalizedRadial_velocity {v : VelocityField} (hv : ContDiff ℝ ∞ v)
    (hrot : ∀ p : SpaceTime, ∀ θ, v (p.1, SwirlBudget.rot θ p.2) = SwirlBudget.rot θ (v p))
    (ℓ δ c : ℝ) :
    (fun q => -q.2.1 * normalizedRadial v ℓ δ c q) = scaled ℓ δ c ℓ (component v 0) := by
  rw [component_reconstruction hv hrot 0 (by decide)]
  funext q
  simp only [normalizedRadial, scaled, radialCoefficient, sample]
  ring

/-- The actual physical equation supplies the entire weak scalar
identity. The source retains the actual normalized curl of internalForce g.
This theorem is local to the support of the test; it asserts no equation
outside the representative's original-fluid agreement region. -/
theorem actual_mean_weak_equation {g : VelocityField} (hg : ContDiff ℝ ∞ g)
    {ℓ δ c : ℝ} (hℓ : ℓ ≠ 0) (hδ : δ ≠ 0)
    (μ : Measure LiftSpace) [μ.IsAddHaarMeasure]
    {Φ : ℝ × LiftSpace → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ)
    (hs : ∀ z ∈ tsupport Φ, 0 < ‖z.2.1‖)
    (hdiv : ∀ z ∈ tsupport Φ, spatialDivergence (meanVelocity g)
      (ℓ ^ 2 * z.1) (physicalSample ℓ δ c (‖z.2.1‖, z.2.2)) = 0)
    (hforce : ∀ z ∈ tsupport Φ,
      (fun y => navierStokesResidual (meanVelocity g)
        (meanPressure (CIVPressureGauge.canonicalPressure g)) (ℓ ^ 2 * z.1) y)
          =ᶠ[𝓝 (physicalSample ℓ δ c (‖z.2.1‖, z.2.2))]
            (fun y => internalForce g (ℓ ^ 2 * z.1, y))) :
    (∫ t, ∫ y, jointWeakIntegrand δ
      (rawLift (normalizedPotential (meanVelocity g) ℓ δ c))
      (fun z => rawLift (swirlCoefficient (meanVelocity g) ℓ δ c) z ^ 2)
      (rawDrift (normalizedRadial (meanVelocity g) ℓ δ c) (normalizedAxial (meanVelocity g) ℓ δ c))
      (fun z => -2 * rawLift (normalizedRadial (meanVelocity g) ℓ δ c) z) Φ (t, y) ∂μ) =
        -(∫ z : ℝ × LiftSpace, Φ z * (ℓ ^ 5 * δ * spatialCurl (internalForce g)
          (ℓ ^ 2 * z.1, physicalSample ℓ δ c (‖z.2.1‖, z.2.2)) 1 / (ℓ * ‖z.2.1‖))
          ∂volume.prod μ) := by
  obtain ⟨a, ha, hs'⟩ := CIVOffAxisProfiles.exists_threshold hc.isCompact hs
  let v := meanVelocity g
  have hv : ContDiff ℝ ∞ v := meanVelocity_contDiff hg
  have hrot : ∀ z : SpaceTime, ∀ θ, v (z.1, SwirlBudget.rot θ z.2) = SwirlBudget.rot θ (v z) := by
    intro z θ
    exact AveragedSwirl.meanVel_rot (hg.continuous.comp (continuous_const.prodMk continuous_id)) θ z.2
  let B := normalizedRadial v ℓ δ c
  let W := normalizedAxial v ℓ δ c
  let A := swirlCoefficient v ℓ δ c
  let Q := normalizedPotential v ℓ δ c
  have hB : ContDiff ℝ ∞ B := normalizedRadial_smooth hv hrot _ _ _
  have hW : ContDiff ℝ ∞ W := normalizedAxial_smooth hv _ _ _
  have hA : ContDiff ℝ ∞ A := swirlCoefficient_smooth hv hrot hℓ
  have hQ : ContDiff ℝ ∞ Q := normalizedPotential_smooth hv hrot _ _ _
  have hV : (fun q => -q.2.1 * B q) = scaled ℓ δ c ℓ (component v 0) :=
    normalizedRadial_velocity hv hrot _ _ _
  have hR := hs
  have hd (z : ℝ × LiftSpace) (hz : z ∈ tsupport Φ) :
      rawDivergence B W z = -2 * rawLift B z := by
    apply rawDivergence_of_incompressible
    rw [hV]
    change meridianDivergence (scaled ℓ δ c ℓ (component v 0))
      (scaled ℓ δ c (ℓ * δ) (component v 2)) (z.1, (‖z.2.1‖, z.2.2)) = 0
    rw [normalized_meridianDivergence_eq_actual hv hrot hℓ hδ
      (p := (z.1, (‖z.2.1‖, z.2.2))) (ne_of_gt (hR z hz)), hdiv z hz, mul_zero]
  have he (z : ℝ × LiftSpace) : rawWeakIntegrand δ B A W Q Φ z =
      jointWeakIntegrand δ (rawLift Q) (fun z => rawLift A z ^ 2)
        (rawDrift B W) (fun z => -2 * rawLift B z) Φ z := by
    by_cases hz : z ∈ tsupport Φ
    · simp only [rawWeakIntegrand, jointWeakIntegrand, hd z hz]
    · exact (jointWeakIntegrand_zero hz δ _ _ _ _).trans
        (jointWeakIntegrand_zero hz δ _ _ _ _).symm
  have h := CIVRawLiftEquation.weak_residual_identity ha hB hA hW hQ μ δ hΦ hc hs'
  simp_rw [he] at h
  rw [h]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    by_cases hz : z ∈ tsupport Φ
    · apply congrArg ((Φ z) * ·)
      change potentialOperator δ (fun q => -q.2.1 * B q) W A Q
        (z.1, (‖z.2.1‖, z.2.2)) = _
      rw [hV]
      exact potentialOperator_actual_mean hg hℓ hδ (ne_of_gt (hR z hz)) (hdiv z hz) (hforce z hz)
    · simp only [image_eq_zero_of_notMem_tsupport hz, zero_mul]

end Mettapedia.FluidDynamics.NavierStokes.CIVActualMeanWeakEquation
