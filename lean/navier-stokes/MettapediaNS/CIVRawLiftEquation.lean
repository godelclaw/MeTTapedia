import MettapediaNS.CIVOffAxisTransport
import MettapediaNS.CIVLiftedWeakEquation

/-!
# Actual off-axis lifted divergence and tested scalar equation

A single constructed coordinate extension reconstructs the raw scalar,
velocity, swirl and physical cylindrical divergence wherever a compact
test is supported. The weak equation uses genuine arbitrary smooth
tests, retains radial diffusion and axial viscosity delta squared, and
retains the nonzero divergence of the four-dimensional radial drift.
No smoothness of square-root composition at the axis is asserted.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVRawLiftEquation

open Set Filter Function MeasureTheory
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint)
open CIVCirculation CIVPotentialLift CIVPartialDiffusion CIVRawScalarSources
open CIVOffAxisProfiles CIVOffAxisTransport CIVActualMeridianMomentum CIVRawPotentialRescaling
open CIVLiftedWeakEquation CIVWeakTimeEquation
open scoped Topology ContDiff

/-- B is minus radial velocity divided by radius; the axial velocity
has its actual anisotropic normalization. -/
def rawDrift (B W : Profile) (p : ℝ × LiftSpace) : LiftSpace :=
  (-rawLift B p • p.2.1, rawLift W p)

/-- The actual physical divergence defect plus the extra radial trace.
For an incompressible physical fluid only the latter remains. -/
def rawDivergence (B W : Profile) (p : ℝ × LiftSpace) : ℝ :=
  rawLift (meridianDivergence (fun q => -q.2.1 * B q) W) p - 2 * rawLift B p

/-- A joint test form, so every derivative falls on the given test. -/
def jointWeakIntegrand (δ : ℝ) (q H : ℝ × LiftSpace → ℝ)
    (b : ℝ × LiftSpace → LiftSpace) (d : ℝ × LiftSpace → ℝ)
    (Φ : ℝ × LiftSpace → ℝ) (p : ℝ × LiftSpace) : ℝ :=
  q p * (directional (1, 0) Φ p + fderiv ℝ Φ p (0, b p) + d p * Φ p +
    partialLaplacian (fun j => (0, radialDirection j)) Φ p +
    δ ^ 2 * directional (0, axialDirection) (directional (0, axialDirection) Φ) p) -
    H p * directional (0, axialDirection) Φ p

def rawWeakIntegrand (δ : ℝ) (B A W Q : Profile)
    (Φ : ℝ × LiftSpace → ℝ) : ℝ × LiftSpace → ℝ :=
  jointWeakIntegrand δ (rawLift Q) (fun p => rawLift A p ^ 2)
    (rawDrift B W) (rawDivergence B W) Φ

theorem drift_energyExtension_eventuallyEq {a : ℝ} (ha : 0 < a) (B W : Profile)
    {p : ℝ × LiftSpace} (hs : a < ‖p.2.1‖ ^ 2 / 2) :
    uncurry (drift (energyExtension a B) (energyExtension a W)) =ᶠ[𝓝 p] rawDrift B W := by
  filter_upwards [lift_energyExtension_eventuallyEq ha B hs,
    lift_energyExtension_eventuallyEq ha W hs] with z hB hW
  change (-lift (energyExtension a B) z.1 z.2 • z.2.1,
    lift (energyExtension a W) z.1 z.2) = _
  rw [show lift (energyExtension a B) z.1 z.2 = rawLift B z from hB,
    show lift (energyExtension a W) z.1 z.2 = rawLift W z from hW]
  rfl

theorem divergence_energyExtension_eq {a : ℝ} (ha : 0 < a) {B W : Profile}
    (hB : ContDiff ℝ ∞ B) (hW : ContDiff ℝ ∞ W)
    {p : ℝ × LiftSpace} (hs : a < ‖p.2.1‖ ^ 2 / 2) :
    liftedDivergence (energyExtension a B) (energyExtension a W) p.1 p.2 =
      rawDivergence B W p := by
  have hr : 0 < ‖p.2.1‖ := by
    by_contra hn
    have hz : ‖p.2.1‖ = 0 := le_antisymm (not_lt.mp hn) (norm_nonneg _)
    rw [hz] at hs
    norm_num at hs
    linarith
  have hd := energyExtension_divergence ha hB hW (p := (p.1, (‖p.2.1‖, p.2.2))) hr hs
  have hb := (lift_energyExtension_eventuallyEq ha B hs).eq_of_nhds
  change _ - 2 * lift (energyExtension a B) p.1 p.2 = _
  rw [show lift (energyExtension a B) p.1 p.2 = rawLift B p from hb]
  exact congrArg (fun x : ℝ => x - 2 * rawLift B p) hd

private theorem slice_germ {F G : ℝ × LiftSpace → LiftSpace} {t : ℝ} {y : LiftSpace}
    (he : F =ᶠ[𝓝 (t, y)] G) : (fun x => F (t, x)) =ᶠ[𝓝 y] fun x => G (t, x) := by
  have hc : Continuous (fun x : LiftSpace => (t, x)) := continuous_const.prodMk continuous_id
  have ht : Tendsto (fun x : LiftSpace => (t, x)) (𝓝 y) (𝓝 (t, y)) := hc.continuousAt.tendsto
  exact he.comp_tendsto ht

/-- A trace of genuine derivatives, not an assigned divergence label.
The result is the physical cylindrical divergence minus 2 B. -/
theorem rawDrift_divergence {B W : Profile} (hB : ContDiff ℝ ∞ B) (hW : ContDiff ℝ ∞ W)
    {t : ℝ} {y : LiftSpace} (hr : 0 < ‖y.1‖) :
    (∑ j : Fin 4, directional (radialDirection j) (fun x => (rawDrift B W (t, x)).1 j) y) +
      directional axialDirection (fun x => (rawDrift B W (t, x)).2) y =
        rawDivergence B W (t, y) := by
  let a := ‖y.1‖ ^ 2 / 4
  have ha : 0 < a := by dsimp [a]; positivity
  have hs : a < ‖y.1‖ ^ 2 / 2 := by dsimp [a]; nlinarith [sq_pos_of_pos hr]
  have hst : (fun p : ℝ × LiftSpace => drift (energyExtension a B) (energyExtension a W) p.1 p.2)
      =ᶠ[𝓝 (t, y)] rawDrift B W :=
    drift_energyExtension_eventuallyEq ha B W (p := (t, y)) hs
  have he : (fun x : LiftSpace => drift (energyExtension a B) (energyExtension a W) t x)
      =ᶠ[𝓝 y] (fun x => rawDrift B W (t, x)) := slice_germ hst
  have hrad (j : Fin 4) :
      directional (radialDirection j) (fun x => (rawDrift B W (t, x)).1 j) y =
        directional (radialDirection j)
          (fun x => (drift (energyExtension a B) (energyExtension a W) t x).1 j) y := by
    have hj : (fun x => (drift (energyExtension a B) (energyExtension a W) t x).1 j)
        =ᶠ[𝓝 y] (fun x => (rawDrift B W (t, x)).1 j) :=
      he.mono (fun x h => congrArg (fun z : LiftSpace => z.1 j) h)
    exact congrArg (fun L : LiftSpace →L[ℝ] ℝ => L (radialDirection j)) hj.fderiv_eq.symm
  have hax : directional axialDirection (fun x => (rawDrift B W (t, x)).2) y =
      directional axialDirection
        (fun x => (drift (energyExtension a B) (energyExtension a W) t x).2) y := by
    have hj : (fun x => (drift (energyExtension a B) (energyExtension a W) t x).2)
        =ᶠ[𝓝 y] (fun x => (rawDrift B W (t, x)).2) :=
      he.mono (fun x h => congrArg Prod.snd h)
    exact congrArg (fun L : LiftSpace →L[ℝ] ℝ => L axialDirection) hj.fderiv_eq.symm
  calc
    _ = (∑ j : Fin 4, directional (radialDirection j)
        (fun x => (drift (energyExtension a B) (energyExtension a W) t x).1 j) y) +
          directional axialDirection
            (fun x => (drift (energyExtension a B) (energyExtension a W) t x).2) y :=
      congrArg₂ (· + ·) (Finset.sum_congr rfl (fun j _ => hrad j)) hax
    _ = _ := (drift_divergence (energyExtension_smooth ha hB)
      (energyExtension_smooth ha hW) t y).trans (divergence_energyExtension_eq ha hB hW (p := (t, y)) hs)

theorem rawDivergence_of_incompressible (B W : Profile) {p : ℝ × LiftSpace}
    (hd : meridianDivergence (fun q => -q.2.1 * B q) W (p.1, (‖p.2.1‖, p.2.2)) = 0) :
    rawDivergence B W p = -2 * rawLift B p := by
  change meridianDivergence (fun q => -q.2.1 * B q) W (p.1, (‖p.2.1‖, p.2.2)) -
    2 * rawLift B p = _
  rw [hd]
  ring

theorem jointWeakIntegrand_zero {Φ : ℝ × LiftSpace → ℝ} {p : ℝ × LiftSpace}
    (hp : p ∉ tsupport Φ) (δ : ℝ) (q H : ℝ × LiftSpace → ℝ)
    (b : ℝ × LiftSpace → LiftSpace) (d : ℝ × LiftSpace → ℝ) :
    jointWeakIntegrand δ q H b d Φ p = 0 := by
  have h0 := image_eq_zero_of_notMem_tsupport hp
  have h1 := fderiv_of_notMem_tsupport ℝ hp
  have h2 (v : ℝ × LiftSpace) : directional v (directional v Φ) p = 0 := by
    have hv : p ∉ tsupport (directional v Φ) :=
      fun h => hp (tsupport_fderiv_apply_subset ℝ v h)
    simp only [directional, fderiv_of_notMem_tsupport ℝ hv, _root_.zero_apply]
  simp only [jointWeakIntegrand, partialLaplacian, h2, Finset.sum_const_zero]
  simp only [h0, directional, h1, _root_.zero_apply, mul_zero, add_zero, sub_zero]

private theorem weakIntegrand_joint {B A W Q : Profile} {Φ : ℝ × LiftSpace → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) (δ : ℝ) (p : ℝ × LiftSpace) :
    weakIntegrand δ B A W Q (fun t y => Φ (t, y)) p.1 p.2 =
      jointWeakIntegrand δ (uncurry (lift Q)) (fun z => lift A z.1 z.2 ^ 2)
        (uncurry (drift B W)) (uncurry (liftedDivergence B W)) Φ p := by
  have h1 : ContDiff ℝ 1 Φ := hΦ.of_le (by simp)
  simp only [jointWeakIntegrand, space_laplacian hΦ, space_second_derivative hΦ]
  simp only [directional, space_derivative h1, time_derivative h1]
  rfl

/-- The exact weak equation of the raw fields on every compact test
strictly above the chosen threshold. All four extensions use the SAME
threshold and reconstruct genuine witnesses on that test's support. -/
theorem weak_residual_identity {a : ℝ} (ha : 0 < a) {B A W Q : Profile}
    (hB : ContDiff ℝ ∞ B) (hA : ContDiff ℝ ∞ A)
    (hW : ContDiff ℝ ∞ W) (hQ : ContDiff ℝ ∞ Q)
    (μ : Measure LiftSpace) [μ.IsAddHaarMeasure] (δ : ℝ)
    {Φ : ℝ × LiftSpace → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ)
    (hs : ∀ p ∈ tsupport Φ, a < ‖p.2.1‖ ^ 2 / 2) :
    (∫ t, ∫ y, rawWeakIntegrand δ B A W Q Φ (t, y) ∂μ) =
      -(∫ p : ℝ × LiftSpace, Φ p *
        rawLift (potentialOperator δ (fun q => -q.2.1 * B q) W A Q) p ∂volume.prod μ) := by
  have he (p : ℝ × LiftSpace) :
      rawWeakIntegrand δ B A W Q Φ p = weakIntegrand δ
        (energyExtension a B) (energyExtension a A) (energyExtension a W) (energyExtension a Q)
        (fun t y => Φ (t, y)) p.1 p.2 := by
    rw [weakIntegrand_joint hΦ]
    by_cases hp : p ∈ tsupport Φ
    · have hsp := hs p hp
      have hb := (drift_energyExtension_eventuallyEq ha B W hsp).eq_of_nhds
      have hq := (lift_energyExtension_eventuallyEq ha Q hsp).eq_of_nhds
      have hA' : lift (energyExtension a A) p.1 p.2 = rawLift A p :=
        (lift_energyExtension_eventuallyEq ha A hsp).eq_of_nhds
      have hd : uncurry (liftedDivergence (energyExtension a B) (energyExtension a W)) p =
          rawDivergence B W p := divergence_energyExtension_eq ha hB hW hsp
      simp only [rawWeakIntegrand, jointWeakIntegrand, hb, hq, hA', hd]
    · exact (jointWeakIntegrand_zero hp δ _ _ _ _).trans
        (jointWeakIntegrand_zero hp δ _ _ _ _).symm
  simp_rw [he]
  rw [CIVLiftedWeakEquation.weak_residual_identity
    (energyExtension_smooth ha hB) (energyExtension_smooth ha hA)
    (energyExtension_smooth ha hW) (energyExtension_smooth ha hQ) μ δ
    (fun t y => Φ (t, y)) hΦ hc]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun p => by
    by_cases hp : p ∈ tsupport Φ
    · have hsp := hs p hp
      have hr : 0 < ‖p.2.1‖ := by
        by_contra hn
        have hz : ‖p.2.1‖ = 0 := le_antisymm (not_lt.mp hn) (norm_nonneg _)
        rw [hz] at hsp
        norm_num at hsp
        linarith
      have hop := energyExtension_operator ha (B := B) (W := W) hA hQ δ
        (p := (p.1, (‖p.2.1‖, p.2.2))) hr hsp
      apply congrArg ((Φ p) * ·)
      simpa only [profileAt, radialEnergy, planePoint, rawLift] using hop
    · simp only [image_eq_zero_of_notMem_tsupport hp, zero_mul]

end Mettapedia.FluidDynamics.NavierStokes.CIVRawLiftEquation
