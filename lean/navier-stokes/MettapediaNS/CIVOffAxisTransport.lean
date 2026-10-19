import MettapediaNS.CIVOffAxisProfiles
import MettapediaNS.CIVRawPotentialRescaling

/-!
# Exact transport of the actual off-axis scalar operator

The coordinate extension agrees with every actual observation on an
open neighbourhood above its threshold. Genuine derivatives and the
complete scalar residual commute with this change of coordinates.
The physical cylindrical divergence is retained separately from the
additional divergence of the four-dimensional radial lift.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVOffAxisTransport

open Set Filter Function MeasureTheory
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint partialS partialZ)
open _root_.NavierStokes.AxisymmetricResidual (partialT)
open CIVCirculation CIVPartialDiffusion CIVComponentRescaling CIVRawCirculationRescaling
open CIVRawMeridionalCurl CIVRawPotentialRescaling CIVActualMeridianMomentum
open CIVPotentialRescaling CIVAxisymmetricVorticity CIVOffAxisProfiles CIVPrelimitComponentBounds
open scoped Topology ContDiff

private abbrev dt : ProfilePoint := (1, (0, 0))
private abbrev dr : ProfilePoint := spaceDirection 0
private abbrev dz : ProfilePoint := spaceDirection 1

/-- Observe an energy profile in the actual raw-radius coordinates. -/
def observe (F : Profile) : Profile := uncurry (planeLift F)

theorem observe_smooth {F : Profile} (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (observe F) :=
  planeLift_smooth hF

theorem radial_observe {F : Profile} (hF : ContDiff ℝ ∞ F) :
    directional dr (observe F) = fun p => p.2.1 * observe (partialS F) p := by
  funext p
  change directional (0, (1, 0)) (observe F) p = _
  rw [directional_space ((observe_smooth hF).differentiable (by simp))]
  change fderiv ℝ (planeLift F p.1) p.2 (1, 0) = _
  rw [fderiv_planeLift hF]
  simp only [observe, uncurry, planeLift, mul_one, mul_zero, add_zero]
  ring

theorem axial_observe {F : Profile} (hF : ContDiff ℝ ∞ F) :
    directional dz (observe F) = observe (partialZ F) := by
  funext p
  change directional (0, (0, 1)) (observe F) p = _
  rw [directional_space ((observe_smooth hF).differentiable (by simp))]
  change fderiv ℝ (planeLift F p.1) p.2 (0, 1) = _
  rw [fderiv_planeLift hF]
  simp only [observe, uncurry, planeLift, mul_one, mul_zero, zero_add]

theorem temporal_observe {F : Profile} (hF : ContDiff ℝ ∞ F) (p : ProfilePoint) :
    directional dt (observe F) p = partialT F (planePoint p.1 p.2) := by
  rw [← deriv_time_eq_directional ((observe_smooth hF).differentiable (by simp))]
  exact deriv_planeLift hF p.1 p.2

theorem radial_second_observe {F : Profile} (hF : ContDiff ℝ ∞ F) :
    directional dr (directional dr (observe F)) = fun p =>
      observe (partialS F) p + p.2.1 ^ 2 * observe (partialS (partialS F)) p := by
  have hs : ContDiff ℝ ∞ (partialS F) := directional_smooth hF (0, (1, 0))
  rw [radial_observe hF, radial_product_derivative (observe_smooth hs), radial_observe hs]
  funext p
  simp only [dr, spaceDirection, ite_true, one_mul]
  ring

theorem axial_second_observe {F : Profile} (hF : ContDiff ℝ ∞ F) :
    directional dz (directional dz (observe F)) = observe (partialZ (partialZ F)) := by
  have hz : ContDiff ℝ ∞ (partialZ F) := directional_smooth hF (0, (0, 1))
  rw [axial_observe hF, axial_observe hz]

/-- The full radial--axial scalar operator commutes with the energy
coordinates off axis, retaining the reduced axial diffusion. -/
theorem operator_observe {Q F : Profile} (hQ : ContDiff ℝ ∞ Q) (hF : ContDiff ℝ ∞ F)
    (B U : Profile) (δ : ℝ) {p : ProfilePoint} (hp : p.2.1 ≠ 0) :
    potentialOperator δ (fun q => -q.2.1 * observe B q) (observe U) (observe F) (observe Q) p =
      anisotropicResidual δ B F U Q (planePoint p.1 p.2) := by
  have hsquare : (fun q => observe F q ^ 2) = observe (fun q => F q ^ 2) := rfl
  unfold potentialOperator
  rw [radial_second_observe hQ, axial_second_observe hQ, radial_observe hQ,
    axial_observe hQ, temporal_observe hQ, hsquare, axial_observe (hF.pow 2)]
  simp only [observe, uncurry, planeLift, anisotropicResidual, planePoint]
  field_simp
  ring

private theorem directional_germ_eq {f g : Profile} {p : ProfilePoint}
    (he : f =ᶠ[𝓝 p] g) (v : ProfilePoint) : directional v f p = directional v g p :=
  congrArg (fun L : ProfilePoint →L[ℝ] ℝ => L v) he.fderiv_eq

/-- Neighbourhood matching retains the real first and second derivatives
of the scalar, and the derivative of the joint quadratic swirl source. -/
theorem potentialOperator_congr {V W A Q V' W' A' Q' : Profile} {p : ProfilePoint}
    (hV : V =ᶠ[𝓝 p] V') (hW : W =ᶠ[𝓝 p] W')
    (hA : A =ᶠ[𝓝 p] A') (hQ : Q =ᶠ[𝓝 p] Q') (δ : ℝ) :
    potentialOperator δ V W A Q p = potentialOperator δ V' W' A' Q' p := by
  have hR := directional_eventuallyEq hQ 0
  have hZ := directional_eventuallyEq hQ 1
  have hsquare : (fun q => A q ^ 2) =ᶠ[𝓝 p] fun q => A' q ^ 2 :=
    hA.mono (fun _ h => congrArg (fun a : ℝ => a ^ 2) h)
  simp only [potentialOperator, hV.eq_of_nhds, hW.eq_of_nhds,
    directional_germ_eq hQ dt, hR.eq_of_nhds, hZ.eq_of_nhds,
    directional_germ_eq hR dr, directional_germ_eq hZ dz, directional_germ_eq hsquare dz]

/-- A common constructed extension transports the complete actual raw
operator on its exact open agreement domain. -/
theorem energyExtension_operator {a : ℝ} (ha : 0 < a) {B A W Q : Profile}
    (hA : ContDiff ℝ ∞ A) (hQ : ContDiff ℝ ∞ Q) (δ : ℝ)
    {p : ProfilePoint} (hR : 0 < p.2.1) (hs : a < p.2.1 ^ 2 / 2) :
    anisotropicResidual δ (energyExtension a B) (energyExtension a A) (energyExtension a W)
      (energyExtension a Q) (planePoint p.1 p.2) =
        potentialOperator δ (fun q => -q.2.1 * B q) W A Q p := by
  rw [← operator_observe (energyExtension_smooth ha hQ) (energyExtension_smooth ha hA)
    (energyExtension a B) (energyExtension a W) δ (ne_of_gt hR)]
  apply potentialOperator_congr _ (plane_energyExtension_eventuallyEq ha W hR hs)
    (plane_energyExtension_eventuallyEq ha A hR hs) (plane_energyExtension_eventuallyEq ha Q hR hs)
  exact (plane_energyExtension_eventuallyEq ha B hR hs).mono
    (fun q h => congrArg ((-q.2.1) * ·) h)

theorem divergence_observe {B U : Profile} (hB : ContDiff ℝ ∞ B) (hU : ContDiff ℝ ∞ U)
    {p : ProfilePoint} (hp : p.2.1 ≠ 0) :
    meridianDivergence (fun q => -q.2.1 * observe B q) (observe U) p =
      profileDivergence B U (planePoint p.1 p.2) := by
  have hr : directional dr (fun q => -q.2.1 * observe B q) =
      fun q => -observe B q - q.2.1 ^ 2 * observe (partialS B) q := by
    have he : (fun q => -q.2.1 * observe B q) = fun q => (-1 : ℝ) * (q.2.1 * observe B q) := by
      funext q
      ring
    rw [he, directional_const_mul (contDiff_snd.fst.mul (observe_smooth hB)),
      radial_product_derivative (observe_smooth hB), radial_observe hB]
    funext q
    simp only [dr, spaceDirection, ite_true, one_mul]
    ring
  unfold meridianDivergence
  rw [hr, axial_observe hU]
  simp only [profileDivergence, observe, uncurry, planeLift, planePoint]
  field_simp
  ring

/-- Local cylindrical divergence commutes with a common constructed
extension. Its value is not the divergence of the radial lift. -/
theorem energyExtension_divergence {a : ℝ} (ha : 0 < a) {B W : Profile}
    (hB : ContDiff ℝ ∞ B) (hW : ContDiff ℝ ∞ W)
    {p : ProfilePoint} (hR : 0 < p.2.1) (hs : a < p.2.1 ^ 2 / 2) :
    profileDivergence (energyExtension a B) (energyExtension a W) (planePoint p.1 p.2) =
      meridianDivergence (fun q => -q.2.1 * B q) W p := by
  rw [← divergence_observe (energyExtension_smooth ha hB) (energyExtension_smooth ha hW)
    (ne_of_gt hR)]
  have hV : (fun q => -q.2.1 * observe (energyExtension a B) q) =ᶠ[𝓝 p]
      (fun q => -q.2.1 * B q) :=
    (plane_energyExtension_eventuallyEq ha B hR hs).mono
      (fun q h => congrArg ((-q.2.1) * ·) h)
  have hU : observe (energyExtension a W) =ᶠ[𝓝 p] W :=
    plane_energyExtension_eventuallyEq ha W hR hs
  simp only [meridianDivergence, directional_germ_eq hV dr, hV.eq_of_nhds,
    directional_germ_eq hU dz]

end Mettapedia.FluidDynamics.NavierStokes.CIVOffAxisTransport
