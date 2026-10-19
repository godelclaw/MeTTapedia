import MettapediaNS.CIVRawMeridionalCurl

/-!
# The actual potential-vorticity equation without energy profiles

Smooth signed-radius coefficients are reconstructed from one actual
equivariant Cartesian velocity. Their meridional curl is the equation
for its actual potential vorticity. The original momentum germ supplies
the same Cartesian force; no bound on derivatives of that force is
asserted by this local classical identity.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVActualPotentialEquation

open Set Filter Function MeasureTheory
open _root_.NavierStokes.ProblemStatement
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint)
open _root_.NavierStokes.AxisymmetricResidual (pack)
open _root_.NavierStokes.SpatialCurl
open CIVComponentRescaling CIVPartialDiffusion CIVActualCirculation CIVRawCirculationRescaling
open CIVRawPotentialVorticity CIVSwirlAxisBound CIVSmoothAxisDivision
open CIVActualMeridianMomentum CIVRawMeridionalCurl
open scoped Topology ContDiff

private abbrev dt : ProfilePoint := (1, (0, 0))
private abbrev dr : ProfilePoint := spaceDirection 0
private abbrev dz : ProfilePoint := spaceDirection 1

def radialCoefficient (v : VelocityField) : Profile := axisQuotient (component v 0)
def angularCoefficient (v : VelocityField) : Profile := axisQuotient (component v 1)

theorem radialCoefficient_smooth {v : VelocityField} (hv : ContDiff ℝ ∞ v)
    (hrot : ∀ p : SpaceTime, ∀ θ, v (p.1, SwirlBudget.rot θ p.2) = SwirlBudget.rot θ (v p)) :
    ContDiff ℝ ∞ (radialCoefficient v) :=
  CIVMeridianProfiles.component_quotient_smooth hv hrot 0 (by decide)

theorem angularCoefficient_smooth {v : VelocityField} (hv : ContDiff ℝ ∞ v)
    (hrot : ∀ p : SpaceTime, ∀ θ, v (p.1, SwirlBudget.rot θ p.2) = SwirlBudget.rot θ (v p)) :
    ContDiff ℝ ∞ (angularCoefficient v) :=
  CIVMeridianProfiles.component_quotient_smooth hv hrot 1 (by decide)

/-- These coefficients reconstruct the same meridian components,
including on the axis. -/
theorem component_reconstruction {v : VelocityField} (hv : ContDiff ℝ ∞ v)
    (hrot : ∀ p : SpaceTime, ∀ θ, v (p.1, SwirlBudget.rot θ p.2) = SwirlBudget.rot θ (v p))
    (i : Fin 3) (hi : i ≠ 2) :
    component v i = fun p => p.2.1 * axisQuotient (component v i) p := by
  have hc := CIVMeridianProfiles.component_smooth hv i
  have hz (t z : ℝ) : component v i (t, (0, z)) = 0 :=
    CIVMeridianProfiles.horizontal_axis_zero t z hi (hrot (t, pack 0 0 z) Real.pi)
  funext p
  have hh := radius_mul_quotientIntegral hc p
  rw [quotientIntegral_eq_axisQuotient hc hz, hz, sub_zero] at hh
  exact hh.symm

/-- The same actual potential scalar fixes the axial radial derivative.
This is a reconstruction identity, not an independent evolution law. -/
theorem potential_relation {v : VelocityField} (hv : ContDiff ℝ ∞ v)
    (hrot : ∀ p : SpaceTime, ∀ θ, v (p.1, SwirlBudget.rot θ p.2) = SwirlBudget.rot θ (v p)) :
    directional dr (component v 2) =
      fun p => p.2.1 * (directional dz (radialCoefficient v) p - actualPotential v p) := by
  have hV := CIVMeridianProfiles.component_smooth hv 0
  have hW := CIVMeridianProfiles.component_smooth hv 2
  have hC := radialCoefficient_smooth hv hrot
  have hVo (p : ProfilePoint) : component v 0 (p.1, (-p.2.1, p.2.2)) = -component v 0 p := by
    simpa using CIVMeridianProfiles.component_reflection p 0 (hrot (CIVMeridianProfiles.meridianPoint p) Real.pi)
  have hWe (p : ProfilePoint) : component v 2 (p.1, (-p.2.1, p.2.2)) = component v 2 p := by
    simpa using CIVMeridianProfiles.component_reflection p 2 (hrot (CIVMeridianProfiles.meridianPoint p) Real.pi)
  have he : component v 0 = fun p => p.2.1 * radialCoefficient v p :=
    component_reconstruction hv hrot 0 (by decide)
  have hZ : directional dz (component v 0) = fun p => p.2.1 * directional dz (radialCoefficient v) p := by
    rw [he, radial_product_derivative hC]
    simp only [dz, spaceDirection, show (1 : Fin 2) ≠ 0 by decide, ite_false, zero_mul, zero_add]
  funext p
  have hh := radius_mul_scalar hV hW hVo hWe 1 p
  change p.2.1 * actualPotential v p = numerator 1 (component v 0) (component v 2) p at hh
  simp only [numerator, one_pow, one_mul, hZ] at hh
  linarith

/-- The actual radial residual is the smooth coefficient formula. -/
theorem radialMomentum_eq_residual {v : VelocityField} (hv : ContDiff ℝ ∞ v)
    (hrot : ∀ p : SpaceTime, ∀ θ, v (p.1, SwirlBudget.rot θ p.2) = SwirlBudget.rot θ (v p))
    (P : Profile) {p : ProfilePoint} (hp : p.2.1 ≠ 0) :
    radialMomentum (radialCoefficient v) (angularCoefficient v) (component v 2) P p =
      radialResidual (component v 0) (component v 1) (component v 2) P p := by
  have hC := radialCoefficient_smooth hv hrot
  have hV : component v 0 = fun q => q.2.1 * radialCoefficient v q :=
    component_reconstruction hv hrot 0 (by decide)
  have hS : component v 1 = fun q => q.2.1 * angularCoefficient v q :=
    component_reconstruction hv hrot 1 (by decide)
  rw [hV, hS]
  unfold radialMomentum radialResidual
  rw [radial_product_second hC dr, radial_product_second hC dz,
    radial_product_derivative hC dt, radial_product_derivative hC dr,
    radial_product_derivative hC dz]
  simp only [dt, dr, dz, spaceDirection, show (1 : Fin 2) ≠ 0 by decide,
    ite_false, ite_true, zero_mul, one_mul, zero_add]
  field_simp
  ring

/-- The axial curvature term is reconstructed from actual Q, not
postulated as a new profile. -/
theorem axialMomentum_eq_residual {v : VelocityField} (hv : ContDiff ℝ ∞ v)
    (hrot : ∀ p : SpaceTime, ∀ θ, v (p.1, SwirlBudget.rot θ p.2) = SwirlBudget.rot θ (v p))
    (P : Profile) {p : ProfilePoint} (hp : p.2.1 ≠ 0) :
    axialMomentum (radialCoefficient v) (component v 2) (actualPotential v) P p =
      axialResidual (component v 0) (component v 2) P p := by
  have hV : component v 0 = fun q => q.2.1 * radialCoefficient v q :=
    component_reconstruction hv hrot 0 (by decide)
  have hR : directional dr (component v 2) p / p.2.1 =
      directional dz (radialCoefficient v) p - actualPotential v p := by
    rw [potential_relation hv hrot]
    exact mul_div_cancel_left₀ _ hp
  unfold axialMomentum axialResidual
  rw [hR, hV]
  ring

theorem coefficientDivergence_eq_actual {v : VelocityField} (hv : ContDiff ℝ ∞ v)
    (hrot : ∀ p : SpaceTime, ∀ θ, v (p.1, SwirlBudget.rot θ p.2) = SwirlBudget.rot θ (v p))
    {p : ProfilePoint} (hp : p.2.1 ≠ 0) :
    coefficientDivergence (radialCoefficient v) (component v 2) p =
      spatialDivergence v p.1 (meridian p.2) := by
  have hV : component v 0 = fun q => q.2.1 * radialCoefficient v q :=
    component_reconstruction hv hrot 0 (by decide)
  have he : coefficientDivergence (radialCoefficient v) (component v 2) p =
      meridianDivergence (component v 0) (component v 2) p := by
    unfold coefficientDivergence meridianDivergence
    rw [hV, radial_product_derivative (radialCoefficient_smooth hv hrot)]
    simp only [spaceDirection, ite_true, one_mul]
    field_simp
    ring
  exact he.trans (divergence_eq_actual hv (fun θ y => hrot (p.1, y) θ) hp)

/-- The weighted scalar residual is the curl of the SAME actual force.
Momentum is required only as a spatial germ at the observed point. -/
theorem weightedResidual_eq_force_curl {v F : VelocityField} {P : PressureField}
    (hv : ContDiff ℝ ∞ v) (hF : ContDiff ℝ ∞ F) (hP : ContDiff ℝ ∞ P)
    (hrot : ∀ p : SpaceTime, ∀ θ, v (p.1, SwirlBudget.rot θ p.2) = SwirlBudget.rot θ (v p))
    {p : ProfilePoint} (hp : p.2.1 ≠ 0)
    (hforce : (fun y => navierStokesResidual v P p.1 y) =ᶠ[𝓝 (meridian p.2)] fun y => F (p.1, y)) :
    weightedResidual (radialCoefficient v) (angularCoefficient v) (component v 2)
      (actualPotential v) p = spatialCurl F (CIVMeridianProfiles.meridianPoint p) 1 := by
  have hC := radialCoefficient_smooth hv hrot
  have hA := angularCoefficient_smooth hv hrot
  have hW := CIVMeridianProfiles.component_smooth hv 2
  have hQ := actualPotential_smooth hv hrot
  have hPr := meridianPressure_smooth hP
  have hMr := radialMomentum_smooth hC hA hW hPr
  have hMz := axialMomentum_smooth hC hW hQ hPr
  have hf := residuals_eq_force_germ hv hP (fun θ y => hrot (p.1, y) θ) hp hforce
  have haxis : ∀ᶠ y : CIVCirculation.Plane in 𝓝 p.2, y.1 ≠ 0 :=
    continuous_fst.continuousAt.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hp)
  have hMrF : (fun y => radialMomentum (radialCoefficient v) (angularCoefficient v)
      (component v 2) (meridianPressure P) (p.1, y)) =ᶠ[𝓝 p.2] fun y => component F 0 (p.1, y) := by
    filter_upwards [haxis, hf.1] with y hy hFy
    exact (radialMomentum_eq_residual hv hrot (meridianPressure P) hy).trans hFy
  have hMzF : (fun y => axialMomentum (radialCoefficient v) (component v 2)
      (actualPotential v) (meridianPressure P) (p.1, y)) =ᶠ[𝓝 p.2] fun y => component F 2 (p.1, y) := by
    filter_upwards [haxis, hf.2] with y hy hFy
    exact (axialMomentum_eq_residual hv hrot (meridianPressure P) hy).trans hFy
  have hR : directional dz (radialMomentum (radialCoefficient v) (angularCoefficient v)
      (component v 2) (meridianPressure P)) p = directional dz (component F 0) p := by
    change directional (0, (0, 1)) _ p = directional (0, (0, 1)) _ p
    rw [directional_space (hMr.differentiable (by simp)),
      directional_space ((CIVMeridianProfiles.component_smooth hF 0).differentiable (by simp))]
    exact congrArg (fun L : CIVCirculation.Plane →L[ℝ] ℝ => L (0, 1)) hMrF.fderiv_eq
  have hZ : directional dr (axialMomentum (radialCoefficient v) (component v 2)
      (actualPotential v) (meridianPressure P)) p = directional dr (component F 2) p := by
    change directional (0, (1, 0)) _ p = directional (0, (1, 0)) _ p
    rw [directional_space (hMz.differentiable (by simp)),
      directional_space ((CIVMeridianProfiles.component_smooth hF 2).differentiable (by simp))]
    exact congrArg (fun L : CIVCirculation.Plane →L[ℝ] ℝ => L (1, 0)) hMzF.fderiv_eq
  rw [← curl_momentum hC hA hW hQ hPr (potential_relation hv hrot), hR, hZ]
  simpa only [numerator, one_pow, one_mul] using numerator_one_eq_curl hF p

/-- The physical potential-vorticity residual at viscosity one. The
radial Laplacian retains its extra three-over-r curvature term. -/
def scalarResidual (v : VelocityField) : Profile := fun p =>
  directional dt (actualPotential v) p + component v 0 p * directional dr (actualPotential v) p +
    component v 2 p * directional dz (actualPotential v) p -
    directional dr (directional dr (actualPotential v)) p -
    directional dz (directional dz (actualPotential v)) p -
    3 * directional dr (actualPotential v) p / p.2.1 -
    directional dz (fun q => angularCoefficient v q ^ 2) p

/-- Actual momentum and physical incompressibility imply the classical
potential-vorticity equation off axis. No uniform curl-force bound is
part of this identity. -/
theorem scalarResidual_eq_force_curl {v F : VelocityField} {P : PressureField}
    (hv : ContDiff ℝ ∞ v) (hF : ContDiff ℝ ∞ F) (hP : ContDiff ℝ ∞ P)
    (hrot : ∀ p : SpaceTime, ∀ θ, v (p.1, SwirlBudget.rot θ p.2) = SwirlBudget.rot θ (v p))
    {p : ProfilePoint} (hp : p.2.1 ≠ 0)
    (hdiv : spatialDivergence v p.1 (meridian p.2) = 0)
    (hforce : (fun y => navierStokesResidual v P p.1 y) =ᶠ[𝓝 (meridian p.2)] fun y => F (p.1, y)) :
    scalarResidual v p = spatialCurl F (CIVMeridianProfiles.meridianPoint p) 1 / p.2.1 := by
  have hc := weightedResidual_eq_force_curl hv hF hP hrot hp hforce
  have hd : coefficientDivergence (radialCoefficient v) (component v 2) p = 0 :=
    (coefficientDivergence_eq_actual hv hrot hp).trans hdiv
  have hV : component v 0 p = p.2.1 * radialCoefficient v p :=
    congrFun (component_reconstruction hv hrot 0 (by decide)) p
  apply (eq_div_iff hp).mpr
  calc
    scalarResidual v p * p.2.1 = weightedResidual (radialCoefficient v) (angularCoefficient v)
        (component v 2) (actualPotential v) p := by
      unfold scalarResidual weightedResidual
      rw [hd, mul_zero, add_zero, hV]
      field_simp
      ring
    _ = _ := hc

end Mettapedia.FluidDynamics.NavierStokes.CIVActualPotentialEquation
