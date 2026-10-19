import MettapediaNS.CIVActualMeanWeakEquation
import MettapediaNS.CIVCurlForcePairing

/-!
# Actual off-axis curl-force price from amplitudes

The radial and axial force profiles are reconstructed from the same
Cartesian force. Their normalized curl agrees with the force in the
actual scalar equation. A common coordinate extension and integration
by parts give an amplitude-only price for every off-axis compact test.
Qualitative smoothness is used separately for each representative; no
uniform derivative of the force occurs in the estimate.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVRawCurlForce

open Set Filter Function MeasureTheory
open _root_.NavierStokes.ProblemStatement
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint)
open _root_.NavierStokes.SpatialCurl
open CIVCirculation CIVPotentialLift CIVPartialDiffusion CIVComponentRescaling CIVRawCirculationRescaling
open CIVRawPotentialVorticity CIVRawScalarSources CIVActualPotentialEquation CIVRawMeridionalCurl
open CIVOffAxisProfiles CIVOffAxisTransport CIVCurlForcePairing CIVAngularEquation CIVAngularSmooth
open scoped Topology ContDiff

private abbrev dr : ProfilePoint := spaceDirection 0
private abbrev dz : ProfilePoint := spaceDirection 1

/-- Here B is the POSITIVE radial force divided by radius. This sign
is opposite to the drift's minus-radial-velocity coefficient. -/
def rawSource (δ : ℝ) (B U : Profile) : Profile := fun p =>
  δ ^ 2 * directional dz B p - directional dr U p / p.2.1

/-- The extension preserves the actual force derivatives wherever its
cutoff is constant. The division is justified only at positive radius. -/
theorem energyExtension_source {a : ℝ} (ha : 0 < a) {B U : Profile}
    (hB : ContDiff ℝ ∞ B) (hU : ContDiff ℝ ∞ U) (δ : ℝ)
    {p : ℝ × LiftSpace} (hs : a < ‖p.2.1‖ ^ 2 / 2) :
    normalizedForceSource δ (energyExtension a B) (energyExtension a U) p.1 p.2 =
      rawLift (rawSource δ B U) p := by
  have hr : 0 < ‖p.2.1‖ := by
    by_contra hn
    have hz : ‖p.2.1‖ = 0 := le_antisymm (not_lt.mp hn) (norm_nonneg _)
    rw [hz] at hs
    norm_num at hs
    linarith
  let q : ProfilePoint := (p.1, (‖p.2.1‖, p.2.2))
  have heB : observe (energyExtension a B) =ᶠ[𝓝 q] B :=
    plane_energyExtension_eventuallyEq ha B hr hs
  have heU : observe (energyExtension a U) =ᶠ[𝓝 q] U :=
    plane_energyExtension_eventuallyEq ha U hr hs
  have hz : observe (_root_.NavierStokes.AxisymmetricFields.partialZ (energyExtension a B)) q =
      directional dz B q := by
    rw [← axial_observe (energyExtension_smooth ha hB)]
    exact congrArg (fun L : ProfilePoint →L[ℝ] ℝ => L dz) heB.fderiv_eq
  have hrad : q.2.1 * observe (_root_.NavierStokes.AxisymmetricFields.partialS (energyExtension a U)) q =
      directional dr U q := by
    rw [← congrFun (radial_observe (energyExtension_smooth ha hU)) q]
    exact congrArg (fun L : ProfilePoint →L[ℝ] ℝ => L dr) heU.fderiv_eq
  have he : observe (_root_.NavierStokes.AxisymmetricFields.partialS (energyExtension a U)) q =
      directional dr U q / q.2.1 := (eq_div_iff (ne_of_gt hr)).mpr (by simpa only [mul_comm] using hrad)
  change δ ^ 2 * observe (_root_.NavierStokes.AxisymmetricFields.partialZ (energyExtension a B)) q -
    observe (_root_.NavierStokes.AxisymmetricFields.partialS (energyExtension a U)) q = _
  rw [hz, he]
  rfl

/-- Actual raw profiles inherit the existing amplitude-only curl price.
All extension derivatives disappear from the right-hand side. -/
theorem pairing_abs_le {a : ℝ} (ha : 0 < a) {B U : Profile}
    (hB : ContDiff ℝ ∞ B) (hU : ContDiff ℝ ∞ U)
    {ψ : LiftSpace → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    {δ K : ℝ} (hδ : 0 ≤ δ) (hK : 0 ≤ K) (t : ℝ)
    (hs : ∀ y ∈ tsupport ψ, a < ‖y.1‖ ^ 2 / 2)
    (hfr : ∀ y ∈ tsupport ψ, ‖y.1‖ * |rawLift B (t, y)| ≤ K)
    (hfz : ∀ y ∈ tsupport ψ, |rawLift U (t, y)| ≤ δ * K) :
    |∫ y, rawLift (rawSource δ B U) (t, y) * ψ y| ≤
      K * (δ ^ 2 * axialCost ψ + δ * radialCost ψ) := by
  have hfr' (y : LiftSpace) (hy : y ∈ tsupport ψ) :
      ‖y.1‖ * |lift (energyExtension a B) t y| ≤ K := by
    have he : lift (energyExtension a B) t y = rawLift B (t, y) :=
      (lift_energyExtension_eventuallyEq ha B (p := (t, y)) (hs y hy)).eq_of_nhds
    rw [he]
    exact hfr y hy
  have hfz' (y : LiftSpace) (hy : y ∈ tsupport ψ) :
      |lift (energyExtension a U) t y| ≤ δ * K := by
    have he : lift (energyExtension a U) t y = rawLift U (t, y) :=
      (lift_energyExtension_eventuallyEq ha U (p := (t, y)) (hs y hy)).eq_of_nhds
    rw [he]
    exact hfz y hy
  have he : (∫ y, rawLift (rawSource δ B U) (t, y) * ψ y) =
      ∫ y, normalizedForceSource δ (energyExtension a B) (energyExtension a U) t y * ψ y := by
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      by_cases hy : y ∈ tsupport ψ
      · exact congrArg (fun x : ℝ => x * ψ y)
          (energyExtension_source ha hB hU δ (p := (t, y)) (hs y hy)).symm
      · simp only [image_eq_zero_of_notMem_tsupport hy, mul_zero]
  rw [he]
  exact force_pairing_abs_le (energyExtension_smooth ha hB) (energyExtension_smooth ha hU)
    hψ hc hδ hK t hfr' hfz'

/-- Both force components use the actual sample and their correct
amplitudes. There is no additional small factor in the cubic force price. -/
def radialForce (F : VelocityField) (ℓ δ c : ℝ) : Profile :=
  scaled ℓ δ c (ℓ ^ 4) (radialCoefficient F)

def axialForce (F : VelocityField) (ℓ δ c : ℝ) : Profile :=
  scaled ℓ δ c (ℓ ^ 3 * δ) (component F 2)

theorem radialForce_reconstruction {F : VelocityField} (hF : ContDiff ℝ ∞ F)
    (hrot : ∀ p : SpaceTime, ∀ θ, F (p.1, SwirlBudget.rot θ p.2) = SwirlBudget.rot θ (F p))
    (ℓ δ c : ℝ) :
    (fun q => q.2.1 * radialForce F ℓ δ c q) = scaled ℓ δ c (ℓ ^ 3) (component F 0) := by
  rw [component_reconstruction hF hrot 0 (by decide)]
  funext q
  simp only [radialForce, scaled, radialCoefficient, sample]
  ring

/-- The source is the SAME actual Cartesian curl that appears in the
normalized potential-vorticity equation. -/
theorem rawSource_eq_curl {F : VelocityField} (hF : ContDiff ℝ ∞ F)
    (hrot : ∀ p : SpaceTime, ∀ θ, F (p.1, SwirlBudget.rot θ p.2) = SwirlBudget.rot θ (F p))
    {ℓ δ c : ℝ} (hℓ : ℓ ≠ 0) (hδ : δ ≠ 0) {p : ProfilePoint} (hR : p.2.1 ≠ 0) :
    rawSource δ (radialForce F ℓ δ c) (axialForce F ℓ δ c) p =
      ℓ ^ 5 * δ * spatialCurl F (ℓ ^ 2 * p.1, physicalSample ℓ δ c p.2) 1 / (ℓ * p.2.1) := by
  have hz : directional dz (component F 0) = fun q => q.2.1 * directional dz (radialCoefficient F) q := by
    rw [component_reconstruction hF hrot 0 (by decide)]
    change directional dz (fun q => q.2.1 * radialCoefficient F q) = _
    rw [radial_product_derivative (radialCoefficient_smooth hF hrot)]
    simp only [dz, spaceDirection, show (1 : Fin 2) ≠ 0 by decide, ite_false, zero_mul, zero_add]
  have hc := numerator_one_eq_curl hF (sample ℓ δ c p)
  simp only [numerator, one_pow, one_mul] at hc
  change directional dz (component F 0) (sample ℓ δ c p) -
    directional dr (component F 2) (sample ℓ δ c p) = _ at hc
  rw [hz] at hc
  change (ℓ * p.2.1) * directional dz (radialCoefficient F) (sample ℓ δ c p) -
    directional dr (component F 2) (sample ℓ δ c p) =
      spatialCurl F (ℓ ^ 2 * p.1, physicalSample ℓ δ c p.2) 1 at hc
  unfold rawSource radialForce axialForce
  rw [directional_scaled ((radialCoefficient_smooth hF hrot).differentiable (by simp) _) 1,
    directional_scaled ((CIVMeridianProfiles.component_smooth hF 2).differentiable (by simp) _) 0,
    ← hc]
  simp only [spaceScale, show (1 : Fin 2) ≠ 0 by decide, ite_false, ite_true]
  field_simp

theorem force_amplitudes {F : VelocityField} (hF : ContDiff ℝ ∞ F)
    (hrot : ∀ p : SpaceTime, ∀ θ, F (p.1, SwirlBudget.rot θ p.2) = SwirlBudget.rot θ (F p))
    {ℓ δ c K : ℝ} (hℓ : 0 ≤ ℓ) (hδ : 0 ≤ δ) (p : ProfilePoint) (hR : 0 ≤ p.2.1)
    (hp : ℓ ^ 3 * ‖F (ℓ ^ 2 * p.1, physicalSample ℓ δ c p.2)‖ ≤ K) :
    p.2.1 * |radialForce F ℓ δ c p| ≤ K ∧ |axialForce F ℓ δ c p| ≤ δ * K := by
  have hcoord (i : Fin 3) :
      ℓ ^ 3 * |F (ℓ ^ 2 * p.1, physicalSample ℓ δ c p.2) i| ≤ K := by
    have hx : |F (ℓ ^ 2 * p.1, physicalSample ℓ δ c p.2) i| ≤
        ‖F (ℓ ^ 2 * p.1, physicalSample ℓ δ c p.2)‖ := by
      simpa only [Real.norm_eq_abs] using
        (PiLp.norm_apply_le (F (ℓ ^ 2 * p.1, physicalSample ℓ δ c p.2)) i)
    exact (mul_le_mul_of_nonneg_left hx (pow_nonneg hℓ 3)).trans hp
  have hr := congrArg abs (congrFun (radialForce_reconstruction hF hrot ℓ δ c) p)
  rw [abs_mul, abs_of_nonneg hR, scaled_component_eq, abs_mul,
    abs_of_nonneg (pow_nonneg hℓ 3)] at hr
  refine ⟨hr.trans_le (hcoord 0), ?_⟩
  change |ℓ ^ 3 * δ * F (ℓ ^ 2 * p.1, physicalSample ℓ δ c p.2) 2| ≤ _
  rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hℓ 3), abs_of_nonneg hδ]
  calc
    _ = δ * (ℓ ^ 3 * |F (ℓ ^ 2 * p.1, physicalSample ℓ δ c p.2) 2|) := by ring
    _ ≤ δ * K := mul_le_mul_of_nonneg_left (hcoord 2) hδ

/-- The actual normalized Cartesian curl force is weakly priced from
its cubic amplitude on the test support. No force derivative is bounded. -/
theorem actual_force_pairing_abs_le {F : VelocityField} (hF : ContDiff ℝ ∞ F)
    (hrot : ∀ p : SpaceTime, ∀ θ, F (p.1, SwirlBudget.rot θ p.2) = SwirlBudget.rot θ (F p))
    {ℓ δ c a K : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) (ha : 0 < a) (hK : 0 ≤ K)
    {ψ : LiftSpace → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (t : ℝ)
    (hs : ∀ y ∈ tsupport ψ, a < ‖y.1‖ ^ 2 / 2)
    (hf : ∀ y ∈ tsupport ψ,
      ℓ ^ 3 * ‖F (ℓ ^ 2 * t, physicalSample ℓ δ c (‖y.1‖, y.2))‖ ≤ K) :
    |∫ y, (ℓ ^ 5 * δ * spatialCurl F
      (ℓ ^ 2 * t, physicalSample ℓ δ c (‖y.1‖, y.2)) 1 / (ℓ * ‖y.1‖)) * ψ y| ≤
        K * (δ ^ 2 * axialCost ψ + δ * radialCost ψ) := by
  have he : (∫ y, (ℓ ^ 5 * δ * spatialCurl F
      (ℓ ^ 2 * t, physicalSample ℓ δ c (‖y.1‖, y.2)) 1 / (ℓ * ‖y.1‖)) * ψ y) =
      ∫ y, rawLift (rawSource δ (radialForce F ℓ δ c) (axialForce F ℓ δ c)) (t, y) * ψ y := by
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      by_cases hy : y ∈ tsupport ψ
      · have hr : 0 < ‖y.1‖ := by
          by_contra hn
          have hz : ‖y.1‖ = 0 := le_antisymm (not_lt.mp hn) (norm_nonneg _)
          have hh := hs y hy
          rw [hz] at hh
          norm_num at hh
          linarith
        exact congrArg (fun x : ℝ => x * ψ y)
          (rawSource_eq_curl hF hrot (ne_of_gt hℓ) (ne_of_gt hδ)
            (p := (t, (‖y.1‖, y.2))) (ne_of_gt hr)).symm
      · simp only [image_eq_zero_of_notMem_tsupport hy, mul_zero]
  rw [he]
  exact pairing_abs_le ha (scaled_smooth (radialCoefficient_smooth hF hrot) _ _ _ _)
    (scaled_smooth (CIVMeridianProfiles.component_smooth hF 2) _ _ _ _)
    hψ hc hδ.le hK t hs
    (fun y hy => (force_amplitudes hF hrot hℓ.le hδ.le (t, (‖y.1‖, y.2)) (norm_nonneg _) (hf y hy)).1)
    (fun y hy => (force_amplitudes hF hrot hℓ.le hδ.le (t, (‖y.1‖, y.2)) (norm_nonneg _) (hf y hy)).2)

end Mettapedia.FluidDynamics.NavierStokes.CIVRawCurlForce
