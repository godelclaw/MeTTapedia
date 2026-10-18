import MettapediaNS.CIVLiftedTimeControl
import MettapediaNS.CIVObservationCost

/-!
# Observation bounds for actual anisotropically rescaled flows

The complete smooth equation yields local time bounds with constants
depending only on local field bounds and the chosen spatial test. These
are the prelimit compactness estimates in CIV, Section 4; no limiting
equation or uniform time derivative of the scalar is assumed.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVPrelimitObservations

open MeasureTheory Set Function
open CIVPartialDiffusion CIVPotentialLift CIVPotentialRescaling CIVLiftedWeakEquation
open CIVLiftedTimeControl CIVObservationCost
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint partialS partialZ)
open _root_.NavierStokes.AxisymmetricResidual (partialT)
open scoped Topology ContDiff NNReal

/-- Smooth profiles give a smooth full anisotropic equation residual. -/
theorem residual_smooth {B F U Q : Profile}
    (hB : ContDiff ℝ ∞ B) (hF : ContDiff ℝ ∞ F)
    (hU : ContDiff ℝ ∞ U) (hQ : ContDiff ℝ ∞ Q) (δ : ℝ) :
    ContDiff ℝ ∞ (anisotropicResidual δ B F U Q) := by
  have hQt : ContDiff ℝ ∞ (partialT Q) := directional_smooth hQ (1, (0, 0))
  have hQs : ContDiff ℝ ∞ (partialS Q) := directional_smooth hQ (0, (1, 0))
  have hQz : ContDiff ℝ ∞ (partialZ Q) := directional_smooth hQ (0, (0, 1))
  have hQss : ContDiff ℝ ∞ (partialS (partialS Q)) := directional_smooth hQs (0, (1, 0))
  have hQzz : ContDiff ℝ ∞ (partialZ (partialZ Q)) := directional_smooth hQz (0, (0, 1))
  have hFz : ContDiff ℝ ∞ (partialZ (fun p => F p ^ 2)) :=
    directional_smooth (hF.pow 2) (0, (0, 1))
  change ProfilePoint → ℝ at B F U Q
  unfold anisotropicResidual
  fun_prop

/-- The spatial adjoint terms, before adding the equation residual. -/
def spatialPairing (δ : ℝ) (B F U Q : Profile) (ψ : LiftSpace → ℝ)
    (t : ℝ) (y : LiftSpace) : ℝ :=
  lift Q t y * (fderiv ℝ ψ y (drift B U t y) + liftedDivergence B U t y * ψ y +
    partialLaplacian radialDirection ψ y +
    δ ^ 2 * directional axialDirection (directional axialDirection ψ) y) -
    (lift F t y) ^ 2 * directional axialDirection ψ y

/-- The actual spatial adjoint terms are integrable against a compact
test, independently of any pointwise residual bound. -/
theorem spatialPairing_integrable {μ : Measure LiftSpace} [μ.IsAddHaarMeasure]
    {B F U Q : Profile} {ψ : LiftSpace → ℝ}
    (hB : ContDiff ℝ ∞ B) (hF : ContDiff ℝ ∞ F)
    (hU : ContDiff ℝ ∞ U) (hQ : ContDiff ℝ ∞ Q)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (δ t : ℝ) :
    Integrable (spatialPairing δ B F U Q ψ t) μ := by
  have hb : Continuous (drift B U t) :=
    ((drift_smooth hB hU).comp (contDiff_const.prodMk contDiff_id)).continuous
  have hd : Continuous (liftedDivergence B U t) :=
    ((liftedDivergence_smooth hB hU).comp (contDiff_const.prodMk contDiff_id)).continuous
  have hq := (lift_slice_smooth hQ t).continuous
  have hH := (lift_slice_smooth hF t).continuous.pow 2
  have hz := (directional_smooth hψ axialDirection).continuous
  have hzz := (directional_smooth (directional_smooth hψ axialDirection) axialDirection).continuous
  have hΔ := (partialLaplacian_smooth hψ radialDirection).continuous
  apply Continuous.integrable_of_hasCompactSupport
  · exact (hq.mul (((((hψ.continuous_fderiv (by simp)).clm_apply hb).add
      (hd.mul hψ.continuous)).add hΔ).add (hzz.const_mul (δ ^ 2)))).sub (hH.mul hz)
  · have hbc : HasCompactSupport (fun y => fderiv ℝ ψ y (drift B U t y)) :=
      (hc.fderiv ℝ).mono (fun y => mt fun hy : fderiv ℝ ψ y = 0 => by simp [hy])
    exact ((((hbc.add hc.mul_left).add (partialLaplacian_compact hc radialDirection)).add
      ((hc.fderiv_apply ℝ axialDirection).fderiv_apply ℝ axialDirection).mul_left).mul_left).sub
      (hc.fderiv_apply ℝ axialDirection).mul_left

/-- Exact derivative of a spatial observation of the actual lifted
profile. The residual remains present, so this applies before removing
the force in the rescaling limit. -/
theorem hasDerivAt_lifted_observation {μ : Measure LiftSpace} [μ.IsAddHaarMeasure]
    {B F U Q : Profile} {ψ : LiftSpace → ℝ}
    (hB : ContDiff ℝ ∞ B) (hF : ContDiff ℝ ∞ F)
    (hU : ContDiff ℝ ∞ U) (hQ : ContDiff ℝ ∞ Q)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (δ t : ℝ) :
    HasDerivAt (fun a => ∫ y, ψ y * lift Q a y ∂μ)
      (∫ y, spatialPairing δ B F U Q ψ t y +
        ψ y * lift (anisotropicResidual δ B F U Q) t y ∂μ) t := by
  have hqt := hasDerivAt_observation (μ := μ) (lift_smooth hQ) hψ.continuous hc t
  have htime (y : LiftSpace) :
      directional (1, 0) (uncurry (lift Q)) (t, y) = lift (partialT Q) t y := by
    have ht := ((lift_smooth hQ).differentiable (by simp) (t, y)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))
    exact ht.deriv.symm.trans (deriv_lift hQ t y)
  simp_rw [htime] at hqt
  have hp := spatial_adjoint_identity (μ := μ) hψ hc (lift_slice_smooth hQ t)
    ((lift_slice_smooth hF t).pow 2)
    (((drift_smooth hB hU).comp (contDiff_const.prodMk contDiff_id)).continuous)
    (((liftedDivergence_smooth hB hU).comp (contDiff_const.prodMk contDiff_id)).continuous)
    (hasWeakDivergence_drift hB hU t μ) radialDirection axialDirection δ
  simp only [Function.comp_def, Function.uncurry, id_eq] at hp
  have hi := spatialPairing_integrable (μ := μ) hB hF hU hQ hψ hc δ t
  have hR := (lift_slice_smooth (residual_smooth hB hF hU hQ δ) t).continuous
  have hir : Integrable (fun y => ψ y * lift (anisotropicResidual δ B F U Q) t y) μ :=
    (hψ.continuous.mul hR).integrable_of_hasCompactSupport hc.mul_right
  have hd : (∫ y, ψ y * lift (partialT Q) t y ∂μ) =
      ∫ y, spatialPairing δ B F U Q ψ t y +
        ψ y * lift (anisotropicResidual δ B F U Q) t y ∂μ := by
    rw [integral_add hi hir, show (∫ y, spatialPairing δ B F U Q ψ t y ∂μ) = _ from hp]
    have hi' : Integrable (fun y => ψ y *
        (-fderiv ℝ (lift Q t) y (drift B U t y) + partialLaplacian radialDirection (lift Q t) y +
          δ ^ 2 * directional axialDirection (directional axialDirection (lift Q t)) y +
          directional axialDirection (fun x => (lift F t x) ^ 2) y)) μ := by
      apply Continuous.integrable_of_hasCompactSupport _ hc.mul_right
      exact hψ.continuous.mul
        ((((((lift_slice_smooth hQ t).continuous_fderiv (by simp)).clm_apply
          (((drift_smooth hB hU).comp (contDiff_const.prodMk contDiff_id)).continuous)).neg.add
          (partialLaplacian_smooth (lift_slice_smooth hQ t) radialDirection).continuous).add
          ((directional_smooth (directional_smooth (lift_slice_smooth hQ t) axialDirection) axialDirection).continuous.const_mul
            (δ ^ 2))).add
          (directional_smooth ((lift_slice_smooth hF t).pow 2) axialDirection).continuous)
    rw [← integral_add hi' hir]
    apply integral_congr_ae
    filter_upwards [] with y
    have he := lifted_residual_eq hQ hF B U δ t y
    rw [deriv_lift hQ] at he
    change ψ y * partialT Q (profileAt t y) = _
    change _ = ψ y * _ + ψ y * anisotropicResidual δ B F U Q (profileAt t y)
    linear_combination ψ y * he
  rw [hd] at hqt
  exact hqt

/-- A finite local bound for the derivative of each actual observation.
It contains no derivative of the scalar or of the swirl. -/
theorem deriv_lifted_observation_abs_le {μ : Measure LiftSpace} [μ.IsAddHaarMeasure]
    {B F U Q : Profile} {ψ : LiftSpace → ℝ}
    (hB : ContDiff ℝ ∞ B) (hF : ContDiff ℝ ∞ F)
    (hU : ContDiff ℝ ∞ U) (hQ : ContDiff ℝ ∞ Q)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (δ t : ℝ)
    (M L D A S G : ℝ≥0) (hδ : δ ^ 2 ≤ A)
    (hq : ∀ y ∈ tsupport ψ, |lift Q t y| ≤ M)
    (hb : ∀ y ∈ tsupport ψ, ‖drift B U t y‖ ≤ L)
    (hd : ∀ y ∈ tsupport ψ, |liftedDivergence B U t y| ≤ D)
    (hH : ∀ y ∈ tsupport ψ, |(lift F t y) ^ 2| ≤ S)
    (hR : ∀ y ∈ tsupport ψ, |lift (anisotropicResidual δ B F U Q) t y| ≤ G) :
    |deriv (fun a => ∫ y, ψ y * lift Q a y ∂μ) t| ≤
      observationCost μ ψ M L D A S G := by
  rw [(hasDerivAt_lifted_observation hB hF hU hQ hψ hc δ t).deriv]
  exact observation_integral_abs_le hψ hc M L D A S G hδ hq hb hd hH hR

/-- Uniform local field bounds control increments of each actual spatial
observation on a whole time interval, including its endpoints. -/
theorem lifted_observation_increment {μ : Measure LiftSpace} [μ.IsAddHaarMeasure]
    {B F U Q : Profile} {ψ : LiftSpace → ℝ} {J : Set ℝ}
    (hB : ContDiff ℝ ∞ B) (hF : ContDiff ℝ ∞ F)
    (hU : ContDiff ℝ ∞ U) (hQ : ContDiff ℝ ∞ Q)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hJ : Convex ℝ J)
    (δ : ℝ) (M L D A S G : ℝ≥0) (hδ : δ ^ 2 ≤ A)
    (hq : ∀ t ∈ J, ∀ y ∈ tsupport ψ, |lift Q t y| ≤ M)
    (hb : ∀ t ∈ J, ∀ y ∈ tsupport ψ, ‖drift B U t y‖ ≤ L)
    (hd : ∀ t ∈ J, ∀ y ∈ tsupport ψ, |liftedDivergence B U t y| ≤ D)
    (hH : ∀ t ∈ J, ∀ y ∈ tsupport ψ, |(lift F t y) ^ 2| ≤ S)
    (hR : ∀ t ∈ J, ∀ y ∈ tsupport ψ,
      |lift (anisotropicResidual δ B F U Q) t y| ≤ G)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    |(∫ y, ψ y * lift Q t y ∂μ) - (∫ y, ψ y * lift Q s y ∂μ)| ≤
      observationCost μ ψ M L D A S G * |t - s| := by
  have hdiff (a : ℝ) (_ : a ∈ J) :
      DifferentiableAt ℝ (fun a => ∫ y, ψ y * lift Q a y ∂μ) a :=
    (hasDerivAt_lifted_observation hB hF hU hQ hψ hc δ a).differentiableAt
  have hbound (a : ℝ) (ha : a ∈ J) :
      ‖deriv (fun a => ∫ y, ψ y * lift Q a y ∂μ) a‖ ≤ observationCost μ ψ M L D A S G := by
    simpa only [Real.norm_eq_abs] using deriv_lifted_observation_abs_le hB hF hU hQ hψ hc δ a
      M L D A S G hδ (hq a ha) (hb a ha) (hd a ha) (hH a ha) (hR a ha)
  simpa only [Real.norm_eq_abs] using
    hJ.norm_image_sub_le_of_norm_deriv_le hdiff hbound hs ht

end Mettapedia.FluidDynamics.NavierStokes.CIVPrelimitObservations
