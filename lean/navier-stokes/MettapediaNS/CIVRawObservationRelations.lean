import MettapediaNS.CIVRawDerivativeObservations
import MettapediaNS.CIVRawPotentialVorticity

/-!
# Relations among the actual raw observations

The radial drift retains its common trace, the diagonal derivative sum
is the genuine lifted divergence off axis, and the scalar-curl relation
retains its axial-viscosity error. The error is bounded without a lower
radius in the constant. These identities precede any weak extraction.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVRawObservationRelations

open Set Filter Function MeasureTheory
open _root_.NavierStokes.ProblemStatement
open _root_.NavierStokes.AxisymmetricFields (Profile)
open CIVPotentialLift CIVPartialDiffusion CIVComponentRescaling CIVRawScalarSources
open CIVRawLiftEquation CIVOffAxisProfiles CIVRawDriftDerivative CIVRawPotentialVorticity
open CIVCirculation CIVActualMeanWeakEquation
open CIVDriftCompactness (Coordinate coordinate)
open CIVDriftReconstruction (basisVector)
open scoped Topology ContDiff RealInnerProductSpace

/-- The same sixth observation determines all four radial components. -/
theorem radial_observation (B W : Profile) (p : ℝ × LiftSpace) (i : Fin 4) :
    CIVRawDriftCompactness.observation B W (some (.inl i)) p =
      (CIVRawDriftCompactness.observation B W none p / 2) * p.2.1 i := by
  change (-rawLift B p) * p.2.1 i = (-2 * rawLift B p / 2) * p.2.1 i
  ring

/-- One common coordinate extension identifies the full diagonal sum. -/
theorem sum_diagonal {B W : Profile} (hB : ContDiff ℝ ∞ B) (hW : ContDiff ℝ ∞ W)
    {p : ℝ × LiftSpace} (hR : 0 < ‖p.2.1‖) :
    (∑ i : Coordinate, CIVRawDerivativeObservations.observation B W i i p) =
      rawDivergence B W p := by
  let a := ‖p.2.1‖ ^ 2 / 4
  have ha : 0 < a := by dsimp [a]; positivity
  have hs : a < ‖p.2.1‖ ^ 2 / 2 := by dsimp [a]; nlinarith [sq_pos_of_pos hR]
  calc
    _ = ∑ i : Coordinate, CIVDriftCompactness.observation
        (energyExtension a B) (energyExtension a W) (i, some i) p := by
      apply Finset.sum_congr rfl
      intro i _
      exact CIVRawDerivativeObservations.observation_energyExtension_eq ha B W hs i i
    _ = _ := (CIVDriftCompactness.sum_diagonal_observation
      (energyExtension_smooth ha hB) (energyExtension_smooth ha hW) p.1 p.2).trans
        (divergence_energyExtension_eq ha hB hW hs)

/-- Physical incompressibility at the actual sampled point identifies
the normalized diagonal sum. No equation is asserted away from that point. -/
theorem normalized_trace {v : VelocityField} (hv : ContDiff ℝ ∞ v)
    (hrot : ∀ z : SpaceTime, ∀ θ,
      v (z.1, SwirlBudget.rot θ z.2) = SwirlBudget.rot θ (v z))
    {ℓ δ c : ℝ} (hℓ : ℓ ≠ 0) (hδ : δ ≠ 0)
    {p : ℝ × LiftSpace} (hR : 0 < ‖p.2.1‖)
    (hd : spatialDivergence v (ℓ ^ 2 * p.1)
      (physicalSample ℓ δ c (‖p.2.1‖, p.2.2)) = 0) :
    (∑ i : Coordinate, CIVRawDerivativeObservations.observation
      (normalizedRadial v ℓ δ c) (normalizedAxial v ℓ δ c) i i p) =
        CIVRawDriftCompactness.observation
          (normalizedRadial v ℓ δ c) (normalizedAxial v ℓ δ c) none p := by
  rw [sum_diagonal (normalizedRadial_smooth hv hrot ℓ δ c)
    (normalizedAxial_smooth hv ℓ δ c) hR]
  apply rawDivergence_of_incompressible
  rw [normalizedRadial_velocity hv hrot ℓ δ c]
  change CIVActualMeridianMomentum.meridianDivergence
    (scaled ℓ δ c ℓ (component v 0)) (scaled ℓ δ c (ℓ * δ) (component v 2))
      (p.1, (‖p.2.1‖, p.2.2)) = 0
  rw [CIVRawPotentialRescaling.normalized_meridianDivergence_eq_actual
    hv hrot hℓ hδ (ne_of_gt hR), hd, mul_zero]

/-- The actual radial derivative of the axial drift is retained. -/
theorem radius_mul_axial_radial_observation {B W : Profile}
    (hB : ContDiff ℝ ∞ B) (hW : ContDiff ℝ ∞ W)
    {p : ℝ × LiftSpace} (hR : 0 < ‖p.2.1‖) (i : Fin 4) :
    ‖p.2.1‖ * CIVRawDerivativeObservations.observation B W (.inr ()) (.inl i) p =
      p.2.1 i * rawLift (directional (spaceDirection 0) W) p := by
  let a := ‖p.2.1‖ ^ 2 / 4
  have ha : 0 < a := by dsimp [a]; positivity
  have hs : a < ‖p.2.1‖ ^ 2 / 2 := by dsimp [a]; nlinarith [sq_pos_of_pos hR]
  rw [CIVRawDerivativeObservations.observation_eq_fderiv hB hW hR,
    ← fderiv_energyExtension_eq ha B W hs,
    CIVDriftBounds.fderiv_drift (energyExtension_smooth ha hB) (energyExtension_smooth ha hW)]
  change ‖p.2.1‖ *
    (lift (NavierStokes.AxisymmetricFields.partialS (energyExtension a W)) p.1 p.2 *
      ⟪p.2.1, (basisVector (.inl i)).1⟫ +
      lift (NavierStokes.AxisymmetricFields.partialZ (energyExtension a W)) p.1 p.2 *
        (basisVector (.inl i)).2) = _
  simp only [basisVector,
    CIVDriftCompactness.direction, radialDirection, EuclideanSpace.inner_basisFun_real,
    mul_zero, add_zero]
  have hj := (energyExtension_jets ha hW (t := p.1) hR hs).2.1
  rw [← hj]
  ring

/-- The complete scalar-curl identity retains the axial diffusion error.
The ratio of a coordinate to the radius, rather than an isolated inverse
radius, is the factor that must be estimated. -/
theorem scalar_curl_identity {B W : Profile}
    (hB : ContDiff ℝ ∞ B) (hW : ContDiff ℝ ∞ W)
    (V : Profile) (δ : ℝ) {p : ℝ × LiftSpace} (hR : 0 < ‖p.2.1‖) (i : Fin 4) :
    CIVRawDerivativeObservations.observation B W (.inr ()) (.inl i) p +
        p.2.1 i * rawLift (scalar δ V W) p =
      δ ^ 2 * rawLift (directional (spaceDirection 1) V) p * (p.2.1 i / ‖p.2.1‖) := by
  have ho := radius_mul_axial_radial_observation hB hW hR i
  dsimp only [rawLift] at ho
  have hRn : ‖p.2.1‖ ≠ 0 := ne_of_gt hR
  simp only [rawLift, scalar, CIVSwirlAxisBound.axisQuotient, hRn, ite_false, numerator]
  apply (mul_left_cancel₀ hRn)
  field_simp [hRn]
  nlinarith only [ho]

/-- Full component C2 data pay this error uniformly down to the axis.
This is a kinematic bound; an actual history must supply the derivative
bound and the vanishing anisotropy parameter. -/
theorem scalar_curl_error_abs_le {B W : Profile}
    (hB : ContDiff ℝ ∞ B) (hW : ContDiff ℝ ∞ W)
    (V : Profile) (δ : ℝ) {p : ℝ × LiftSpace} (hR : 0 < ‖p.2.1‖)
    {M : ℝ} (hM : 0 ≤ M)
    (hV : |rawLift (directional (spaceDirection 1) V) p| ≤ M) (i : Fin 4) :
    |CIVRawDerivativeObservations.observation B W (.inr ()) (.inl i) p +
        p.2.1 i * rawLift (scalar δ V W) p| ≤ δ ^ 2 * M := by
  rw [scalar_curl_identity hB hW V δ hR i, abs_mul, abs_mul,
    abs_of_nonneg (sq_nonneg δ)]
  have hr : |p.2.1 i / ‖p.2.1‖| ≤ 1 := by
    rw [abs_div, abs_of_pos hR, div_le_one hR]
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le p.2.1 i
  calc
    _ ≤ (δ ^ 2 * M) * 1 := mul_le_mul
      (mul_le_mul_of_nonneg_left hV (sq_nonneg δ)) hr (abs_nonneg _) (mul_nonneg (sq_nonneg δ) hM)
    _ = _ := mul_one _

end Mettapedia.FluidDynamics.NavierStokes.CIVRawObservationRelations
