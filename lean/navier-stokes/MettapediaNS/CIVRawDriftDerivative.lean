import MettapediaNS.CIVDriftBounds
import MettapediaNS.CIVOffAxisTransport
import MettapediaNS.CIVRawLiftEquation

/-!
# Spatial derivative bounds in the actual raw coordinates

One local coordinate extension reconstructs the actual first jets at an
off-axis point. The existing lifted derivative bound then applies with
constants paid by those actual jets. The extension threshold disappears
from the resulting bound; no uniform derivative bound on the extension
is asserted. The actual cylindrical velocity V=-R B supplies the weighted
radial and axial derivatives. The statement is off axis and does not
postulate classical smoothness of a raw lift on the axis.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVRawDriftDerivative

open Set Filter Function MeasureTheory
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint partialS partialZ)
open CIVPotentialLift CIVPartialDiffusion CIVComponentRescaling CIVOffAxisProfiles
open CIVOffAxisTransport CIVRawLiftEquation CIVRawScalarSources CIVRawMeridionalCurl
open scoped Topology ContDiff RealInnerProductSpace

private abbrev dr : ProfilePoint := spaceDirection 0
private abbrev dz : ProfilePoint := spaceDirection 1

private theorem slice_germ {F G : (ℝ × LiftSpace) → LiftSpace} {t : ℝ} {y : LiftSpace}
    (he : F =ᶠ[𝓝 (t, y)] G) : (fun x => F (t, x)) =ᶠ[𝓝 y] fun x => G (t, x) :=
  he.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt.tendsto

/-- The derivative of the actual raw drift agrees with that of the
common local extension at its reconstructed point. -/
theorem fderiv_energyExtension_eq {a : ℝ} (ha : 0 < a) (B W : Profile)
    {t : ℝ} {y : LiftSpace} (hs : a < ‖y.1‖ ^ 2 / 2) :
    fderiv ℝ (drift (energyExtension a B) (energyExtension a W) t) y =
      fderiv ℝ (fun x => rawDrift B W (t, x)) y :=
  (slice_germ (drift_energyExtension_eventuallyEq ha B W (p := (t, y)) hs)).fderiv_eq

/-- Value and both first spatial jets are transported together. The
radial factor R is explicit; no bound on the unweighted energy derivative
is introduced. -/
theorem energyExtension_jets {a : ℝ} (ha : 0 < a) {f : Profile}
    (hf : ContDiff ℝ ∞ f) {t : ℝ} {y : LiftSpace} (hR : 0 < ‖y.1‖)
    (hs : a < ‖y.1‖ ^ 2 / 2) :
    lift (energyExtension a f) t y = rawLift f (t, y) ∧
      ‖y.1‖ * lift (partialS (energyExtension a f)) t y = rawLift (directional dr f) (t, y) ∧
      lift (partialZ (energyExtension a f)) t y = rawLift (directional dz f) (t, y) := by
  have he := plane_energyExtension_eventuallyEq ha f (p := (t, (‖y.1‖, y.2))) hR hs
  have hr := congrArg (fun L : ProfilePoint →L[ℝ] ℝ => L dr) he.fderiv_eq
  have hz := congrArg (fun L : ProfilePoint →L[ℝ] ℝ => L dz) he.fderiv_eq
  have hE := energyExtension_smooth ha hf
  refine ⟨(lift_energyExtension_eventuallyEq ha f (p := (t, y)) hs).eq_of_nhds, ?_, ?_⟩
  · have hj := congrFun (radial_observe hE) (t, (‖y.1‖, y.2))
    exact hj.symm.trans hr
  · have hj := congrFun (axial_observe hE) (t, (‖y.1‖, y.2))
    exact hj.symm.trans hz

/-- The same sufficient 4L derivative bound holds for the actual raw
drift, without a positive lower radius in its constant. -/
theorem norm_fderiv_rawDrift_le {B W : Profile}
    (hB : ContDiff ℝ ∞ B) (hW : ContDiff ℝ ∞ W)
    {t : ℝ} {y : LiftSpace} (hR : 0 < ‖y.1‖) {L : ℝ} (hL : 0 ≤ L)
    (hb : |rawLift B (t, y)| ≤ L)
    (hbr : |rawLift B (t, y) + ‖y.1‖ * rawLift (directional dr B) (t, y)| ≤ L)
    (hbz : ‖y.1‖ * |rawLift (directional dz B) (t, y)| ≤ L)
    (hwr : |rawLift (directional dr W) (t, y)| ≤ L)
    (hwz : |rawLift (directional dz W) (t, y)| ≤ L) :
    ‖fderiv ℝ (fun x => rawDrift B W (t, x)) y‖ ≤ 4 * L := by
  let a := ‖y.1‖ ^ 2 / 4
  have ha : 0 < a := by dsimp [a]; positivity
  have hs : a < ‖y.1‖ ^ 2 / 2 := by dsimp [a]; nlinarith [sq_pos_of_pos hR]
  have hjB := energyExtension_jets ha hB (t := t) hR hs
  have hjW := energyExtension_jets ha hW (t := t) hR hs
  rw [← fderiv_energyExtension_eq ha B W hs]
  apply CIVDriftBounds.norm_fderiv_drift_le
    (energyExtension_smooth ha hB) (energyExtension_smooth ha hW) t y hL
  · simpa only [hjB.1] using hb
  · have he : ‖y.1‖ ^ 2 * lift (partialS (energyExtension a B)) t y =
        ‖y.1‖ * rawLift (directional dr B) (t, y) := by
      rw [pow_two, mul_assoc, hjB.2.1]
    simpa only [hjB.1, he] using hbr
  · simpa only [hjB.2.2] using hbz
  · have he : ‖y.1‖ * |lift (partialS (energyExtension a W)) t y| =
        |rawLift (directional dr W) (t, y)| := by
      rw [← abs_of_pos hR, ← abs_mul, hjW.2.1]
    simpa only [he] using hwr
  · simpa only [hjW.2.2] using hwz

/-- The actual signed radial velocity differentiates with both product
terms. This identity is valid before taking any limit. -/
theorem radialVelocity_directional {B : Profile} (hB : ContDiff ℝ ∞ B) (v : ProfilePoint) :
    directional v (fun p => -p.2.1 * B p) =
      fun p => -v.2.1 * B p - p.2.1 * directional v B p := by
  have he : (fun p : ProfilePoint => -p.2.1 * B p) = fun p => (-1 : ℝ) * (p.2.1 * B p) := by
    funext p
    ring
  rw [he, directional_const_mul (contDiff_snd.fst.mul hB), radial_product_derivative hB]
  funext p
  ring

/-- First derivatives of the ACTUAL V,W and the paid quotient B give
the uniform raw derivative bound. The relation V=-R B is retained. -/
theorem norm_fderiv_rawDrift_le_of_velocity {B W V : Profile}
    (hB : ContDiff ℝ ∞ B) (hW : ContDiff ℝ ∞ W)
    (hV : (fun p => -p.2.1 * B p) = V)
    {t : ℝ} {y : LiftSpace} (hR : 0 < ‖y.1‖) {L : ℝ} (hL : 0 ≤ L)
    (hb : |rawLift B (t, y)| ≤ L)
    (hVr : |rawLift (directional dr V) (t, y)| ≤ L)
    (hVz : |rawLift (directional dz V) (t, y)| ≤ L)
    (hWr : |rawLift (directional dr W) (t, y)| ≤ L)
    (hWz : |rawLift (directional dz W) (t, y)| ≤ L) :
    ‖fderiv ℝ (fun x => rawDrift B W (t, x)) y‖ ≤ 4 * L := by
  have hrV : rawLift (directional dr V) (t, y) =
      -rawLift B (t, y) - ‖y.1‖ * rawLift (directional dr B) (t, y) := by
    rw [← hV, radialVelocity_directional hB]
    simp only [rawLift, dr, spaceDirection, ite_true, neg_one_mul]
  have hzV : rawLift (directional dz V) (t, y) =
      -‖y.1‖ * rawLift (directional dz B) (t, y) := by
    rw [← hV, radialVelocity_directional hB]
    simp only [rawLift, dz, spaceDirection, show (1 : Fin 2) ≠ 0 by decide,
      ite_false, neg_zero, zero_mul, zero_sub, neg_mul]
  apply norm_fderiv_rawDrift_le hB hW hR hL hb _ _ hWr hWz
  · have he : rawLift B (t, y) + ‖y.1‖ * rawLift (directional dr B) (t, y) =
        -rawLift (directional dr V) (t, y) := by linarith only [hrV]
    simpa only [he, abs_neg] using hVr
  · have he : ‖y.1‖ * |rawLift (directional dz B) (t, y)| =
        |rawLift (directional dz V) (t, y)| := by
      rw [hzV, abs_mul, abs_neg, abs_of_pos hR]
    simpa only [he] using hVz

end Mettapedia.FluidDynamics.NavierStokes.CIVRawDriftDerivative
