import MettapediaNS.CIVRawDriftDerivative
import MettapediaNS.CIVRawDriftCompactness
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Actual derivative observations through the axis

Each observation is a genuine spatial derivative off axis and is set to
zero on the null axis for measurable weak extraction. No continuity of
the derivative observations on that axis is assumed. Compact bounds for
early representatives follow from a continuous price formed from their
actual raw profiles. Uniform eventual bounds are supplied separately by
the original fluid geometry.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVRawDerivativeObservations

open Set Filter Function MeasureTheory
open _root_.NavierStokes.AxisymmetricFields (Profile)
open CIVPotentialLift CIVPartialDiffusion CIVComponentRescaling CIVRawScalarSources
open CIVRawLiftEquation CIVOffAxisProfiles CIVRawDriftDerivative
open CIVDriftCompactness (Coordinate coordinate direction)
open CIVDriftReconstruction (basisVector coordinate_abs_le norm_basisVector)
open scoped Topology ContDiff NNReal

private abbrev dr := spaceDirection 0
private abbrev dz := spaceDirection 1

/-- The 25 actual raw spatial derivative observations. The assigned
axis value is immaterial to their weak integrals. -/
def observation (B W : Profile) (i j : Coordinate) (p : ℝ × LiftSpace) : ℝ :=
  if p.2.1 = 0 then 0 else directional (direction j) (fun z => coordinate i (rawDrift B W z)) p

theorem observation_measurable (B W : Profile) (i j : Coordinate) :
    Measurable (observation B W i j) := by
  have hs : MeasurableSet {p : ℝ × LiftSpace | p.2.1 = 0} :=
    (isClosed_eq (continuous_fst.comp continuous_snd) continuous_const).measurableSet
  exact Measurable.ite hs measurable_const
    (measurable_fderiv_apply_const ℝ (fun z => coordinate i (rawDrift B W z)) (direction j))

/-- A common local extension retains each actual derivative observation
at its reconstructed point. No extension-derivative estimate is used. -/
theorem observation_energyExtension_eq {a : ℝ} (ha : 0 < a) (B W : Profile)
    {p : ℝ × LiftSpace} (hs : a < ‖p.2.1‖ ^ 2 / 2) (i j : Coordinate) :
    observation B W i j p = CIVDriftCompactness.observation
      (energyExtension a B) (energyExtension a W) (i, some j) p := by
  have hp : p.2.1 ≠ 0 := by
    intro he
    rw [he, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div] at hs
    linarith
  simp only [observation, hp, ite_false]
  have he : (fun z : ℝ × LiftSpace => coordinate i
      (drift (energyExtension a B) (energyExtension a W) z.1 z.2)) =ᶠ[𝓝 p]
      (fun z => coordinate i (rawDrift B W z)) :=
    (drift_energyExtension_eventuallyEq ha B W (p := p) hs).mono
      (fun z hz => congrArg (coordinate i) hz)
  exact congrArg (fun L : (ℝ × LiftSpace) →L[ℝ] ℝ => L (direction j)) he.fderiv_eq.symm

/-- The observed zero-time directional derivative is the corresponding
coordinate of the actual spatial drift derivative off axis. -/
theorem observation_eq_fderiv {B W : Profile} (hB : ContDiff ℝ ∞ B)
    (hW : ContDiff ℝ ∞ W) {t : ℝ} {y : LiftSpace} (hR : 0 < ‖y.1‖) (i j : Coordinate) :
    observation B W i j (t, y) = coordinate i
      (fderiv ℝ (fun x => rawDrift B W (t, x)) y (basisVector j)) := by
  let a := ‖y.1‖ ^ 2 / 4
  have ha : 0 < a := by dsimp [a]; positivity
  have hs : a < ‖y.1‖ ^ 2 / 2 := by dsimp [a]; nlinarith [sq_pos_of_pos hR]
  rw [observation_energyExtension_eq ha B W (p := (t, y)) hs,
    CIVDriftCompactness.observation_derivative_eq
      (energyExtension_smooth ha hB) (energyExtension_smooth ha hW) t y i j,
    fderiv_energyExtension_eq ha B W (t := t) (y := y) hs]
  rfl

/-- An actual off-axis operator bound controls all 25 observations,
including their chosen zero values on the axis. -/
theorem observation_abs_le {B W : Profile} (hB : ContDiff ℝ ∞ B)
    (hW : ContDiff ℝ ∞ W) {p : ℝ × LiftSpace} {L : ℝ} (hL : 0 ≤ L)
    (hD : 0 < ‖p.2.1‖ → ‖fderiv ℝ (fun y => rawDrift B W (p.1, y)) p.2‖ ≤ L)
    (i j : Coordinate) : |observation B W i j p| ≤ L := by
  by_cases hp : p.2.1 = 0
  · simpa only [observation, hp, ite_true, abs_zero] using hL
  · have hR : 0 < ‖p.2.1‖ := norm_pos_iff.mpr hp
    rw [observation_eq_fderiv hB hW hR]
    calc
      _ ≤ ‖fderiv ℝ (fun y => rawDrift B W (p.1, y)) p.2 (basisVector j)‖ := coordinate_abs_le i _
      _ ≤ ‖fderiv ℝ (fun y => rawDrift B W (p.1, y)) p.2‖ * ‖basisVector j‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ (fun y => rawDrift B W (p.1, y)) p.2‖ := by rw [norm_basisVector, mul_one]
      _ ≤ L := hD hR

/-- A continuous compact majorant for each fixed representative. It
need not be uniformly bounded in the rescaling index. -/
def derivativePrice (B W : Profile) (p : ℝ × LiftSpace) : ℝ :=
  |rawLift B p| + ‖p.2.1‖ * |rawLift (directional dr B) p| +
    ‖p.2.1‖ * |rawLift (directional dz B) p| +
    |rawLift (directional dr W) p| + |rawLift (directional dz W) p|

theorem derivativePrice_nonneg (B W : Profile) (p : ℝ × LiftSpace) :
    0 ≤ derivativePrice B W p := by unfold derivativePrice; positivity

theorem derivativePrice_continuous {B W : Profile} (hB : ContDiff ℝ ∞ B)
    (hW : ContDiff ℝ ∞ W) : Continuous (derivativePrice B W) := by
  have hR : Continuous (fun p : ℝ × LiftSpace => ‖p.2.1‖) :=
    (continuous_fst.comp continuous_snd).norm
  exact ((((rawLift_continuous hB.continuous).abs.add
    (hR.mul (rawLift_continuous (directional_smooth hB dr).continuous).abs)).add
    (hR.mul (rawLift_continuous (directional_smooth hB dz).continuous).abs)).add
    (rawLift_continuous (directional_smooth hW dr).continuous).abs).add
    (rawLift_continuous (directional_smooth hW dz).continuous).abs

theorem observation_le_price {B W : Profile} (hB : ContDiff ℝ ∞ B)
    (hW : ContDiff ℝ ∞ W) (p : ℝ × LiftSpace) (i j : Coordinate) :
    |observation B W i j p| ≤ 4 * derivativePrice B W p := by
  have hbr := mul_nonneg (norm_nonneg p.2.1) (abs_nonneg (rawLift (directional dr B) p))
  have hbz := mul_nonneg (norm_nonneg p.2.1) (abs_nonneg (rawLift (directional dz B) p))
  apply observation_abs_le hB hW (mul_nonneg (by norm_num) (derivativePrice_nonneg B W p)) _ i j
  intro hR
  apply norm_fderiv_rawDrift_le hB hW hR (derivativePrice_nonneg B W p)
  · dsimp only [derivativePrice]
    linarith [abs_nonneg (rawLift (directional dr W) p), abs_nonneg (rawLift (directional dz W) p)]
  · have hh := abs_add_le (rawLift B p) (‖p.2.1‖ * rawLift (directional dr B) p)
    rw [abs_mul, abs_of_nonneg (norm_nonneg _)] at hh
    dsimp only [derivativePrice]
    linarith [abs_nonneg (rawLift (directional dr W) p), abs_nonneg (rawLift (directional dz W) p)]
  · dsimp only [derivativePrice]
    linarith [abs_nonneg (rawLift B p), abs_nonneg (rawLift (directional dr W) p),
      abs_nonneg (rawLift (directional dz W) p)]
  · dsimp only [derivativePrice]
    linarith [abs_nonneg (rawLift B p), abs_nonneg (rawLift (directional dz W) p)]
  · dsimp only [derivativePrice]
    linarith [abs_nonneg (rawLift B p), abs_nonneg (rawLift (directional dr W) p)]

/-- Earlier smooth profiles have one finite bound for all 25 derivative
observations on a compact region, even if those observations are not
continuous on the axis. -/
theorem exists_compact_bound {B W : Profile} (hB : ContDiff ℝ ∞ B)
    (hW : ContDiff ℝ ∞ W) {K : Set (ℝ × LiftSpace)} (hK : IsCompact K) :
    ∃ D : ℝ≥0, ∀ p ∈ K, ∀ i j, |observation B W i j p| ≤ D := by
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn (derivativePrice_continuous hB hW).continuousOn
  refine ⟨4 * A.toNNReal, ?_⟩
  intro p hp i j
  have hh : derivativePrice B W p ≤ A :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hA p hp)
  exact (observation_le_price hB hW p i j).trans (by
    simp only [NNReal.coe_mul, NNReal.coe_ofNat]
    exact mul_le_mul_of_nonneg_left (hh.trans (Real.le_coe_toNNReal A)) (by norm_num))

end Mettapedia.FluidDynamics.NavierStokes.CIVRawDerivativeObservations
