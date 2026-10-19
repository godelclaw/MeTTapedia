import MettapediaNS.CIVComponentRescaling
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The swirl coefficient is paid by a radial derivative

Zero swirl on the axis and a bound for its actual first radial
derivative control swirl divided by radius. The axis value is the
derivative itself. For a smooth radial-energy profile this is exactly
the coefficient used by the lifted quadratic swirl source.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVSwirlAxisBound

open Set Filter Function MeasureTheory
open CIVCirculation CIVPartialDiffusion CIVComponentRescaling
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint)
open scoped Topology ContDiff

/-- The continuous-axis value is retained as an actual derivative. -/
def axisQuotient (f : Profile) (p : ProfilePoint) : ℝ :=
  if p.2.1 = 0 then directional (spaceDirection 0) f p else f p / p.2.1

private theorem line_hasDerivAt {f : Profile} {t R z : ℝ}
    (hf : DifferentiableAt ℝ f (t, (R, z))) :
    HasDerivAt (fun a => f (t, (a, z))) (directional (spaceDirection 0) f (t, (R, z))) R := by
  have hc : HasDerivAt (fun a : ℝ => (t, (a, z))) (0, (1, 0)) R :=
    (hasDerivAt_const R t).prodMk ((hasDerivAt_id R).prodMk (hasDerivAt_const R z))
  exact hf.hasFDerivAt.comp_hasDerivAt R hc

/-- A bound on swirl alone is insufficient. The derivative bound and
the genuine zero axis trace supply the bound through the axis. -/
theorem abs_axisQuotient_le {f : Profile} {t z L K R : ℝ}
    (hR : R ∈ Icc 0 L) (haxis : f (t, (0, z)) = 0)
    (hf : ∀ ρ ∈ Icc 0 L, DifferentiableAt ℝ f (t, (ρ, z)))
    (hb : ∀ ρ ∈ Icc 0 L, |directional (spaceDirection 0) f (t, (ρ, z))| ≤ K) :
    |axisQuotient f (t, (R, z))| ≤ K := by
  by_cases hR0 : R = 0
  · subst R
    simpa only [axisQuotient, ite_true] using hb 0 hR
  have hRp : 0 < R := lt_of_le_of_ne hR.1 (Ne.symm hR0)
  have hsub : Icc (0 : ℝ) R ⊆ Icc 0 L := fun ρ hρ => ⟨hρ.1, hρ.2.trans hR.2⟩
  have hsegment := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun ρ : ℝ => f (t, (ρ, z)))
    (f' := fun ρ => directional (spaceDirection 0) f (t, (ρ, z)))
    (fun ρ hρ => (line_hasDerivAt (hf ρ (hsub hρ))).hasDerivWithinAt)
    (fun ρ hρ => by simpa only [Real.norm_eq_abs] using hb ρ (hsub (Ico_subset_Icc_self hρ)))
    R ⟨hR.1, le_rfl⟩
  simp only [haxis, sub_zero, Real.norm_eq_abs] at hsegment
  simp only [axisQuotient, ite_eq_right hR0, abs_div, abs_of_pos hRp]
  exact (div_le_iff₀ hRp).mpr hsegment

/-- Swirl of the same radial-energy profile used by the existing
circulation and source consumers. -/
def profileSwirl (F : Profile) : Profile := fun p => p.2.1 * F (planePoint p.1 p.2)

theorem profileSwirl_smooth {F : Profile} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (profileSwirl F) :=
  contDiff_snd.fst.mul (planeLift_smooth hF)

/-- The derivative-defined axis value agrees with the genuine profile
there as well as away from it. -/
theorem axisQuotient_profileSwirl {F : Profile} (hF : ContDiff ℝ ∞ F) (t R z : ℝ) :
    axisQuotient (profileSwirl F) (t, (R, z)) = F (planePoint t (R, z)) := by
  by_cases hR : R = 0
  · subst R
    simp only [axisQuotient, ite_true]
    have hr : HasFDerivAt (fun p : ProfilePoint => p.2.1)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
        (t, (0, z)) := (hasFDerivAt_snd (𝕜 := ℝ)).fst
    have hg := ((planeLift_smooth hF).differentiable (by simp) (t, (0, z))).hasFDerivAt
    have hh := congrArg (fun L => L (spaceDirection 0)) (hr.mul hg).fderiv
    have he : ((fun p : ProfilePoint => p.2.1) * uncurry (planeLift F)) = profileSwirl F := rfl
    rw [he] at hh
    simpa [directional, spaceDirection, planeLift] using hh
  · simp [axisQuotient, profileSwirl, hR]

/-- This supplies the local coefficient bound used to dominate the
quadratic swirl flux; only the first radial derivative is priced. -/
theorem profile_le_of_radial_derivative {F : Profile} (hF : ContDiff ℝ ∞ F)
    {t z L K R : ℝ} (hR : R ∈ Icc 0 L)
    (hb : ∀ ρ ∈ Icc 0 L, |directional (spaceDirection 0) (profileSwirl F) (t, (ρ, z))| ≤ K) :
    |F (planePoint t (R, z))| ≤ K := by
  rw [← axisQuotient_profileSwirl hF]
  apply abs_axisQuotient_le hR (by simp [profileSwirl])
    (fun ρ _ => (profileSwirl_smooth hF).differentiable (by simp) _) hb

theorem lifted_sq_le_of_radial_derivative {F : Profile} (hF : ContDiff ℝ ∞ F)
    {t L K : ℝ} (hK : 0 ≤ K) (y : CIVPotentialLift.LiftSpace) (hy : ‖y.1‖ ≤ L)
    (hb : ∀ ρ ∈ Icc 0 L,
      |directional (spaceDirection 0) (profileSwirl F) (t, (ρ, y.2))| ≤ K) :
    (CIVPotentialLift.lift F t y) ^ 2 ≤ K ^ 2 := by
  have hh := profile_le_of_radial_derivative hF ⟨norm_nonneg _, hy⟩ hb
  simpa only [sq_abs, CIVPotentialLift.lift, CIVPotentialLift.profileAt,
    CIVPotentialLift.radialEnergy, planePoint] using (sq_le_sq₀ (abs_nonneg _) hK).mpr hh

/-- A reconstructed profile must agree with the actual swirl on a
neighbourhood, so that its radial derivative has the same price. -/
theorem lifted_sq_le_of_swirl_germs {F f : Profile} (hF : ContDiff ℝ ∞ F)
    {t L K : ℝ} (hK : 0 ≤ K) (y : CIVPotentialLift.LiftSpace) (hy : ‖y.1‖ ≤ L)
    (hmatch : ∀ ρ ∈ Icc 0 L, f =ᶠ[𝓝 (t, (ρ, y.2))] profileSwirl F)
    (hb : ∀ ρ ∈ Icc 0 L, |directional (spaceDirection 0) f (t, (ρ, y.2))| ≤ K) :
    (CIVPotentialLift.lift F t y) ^ 2 ≤ K ^ 2 := by
  apply lifted_sq_le_of_radial_derivative hF hK y hy
  intro ρ hρ
  unfold directional
  rw [← (hmatch ρ hρ).fderiv_eq]
  exact hb ρ hρ

/-- The existing swirl-source limit now receives its domination from
actual first radial derivatives and reconstruction germs. The same
profiles supply circulation, swirl, and its source. -/
theorem swirl_pairing_tendsto_zero_of_radial_derivatives {F f : ℕ → Profile}
    (hF : ∀ n, ContDiff ℝ ∞ (F n)) {b : ℝ}
    (hpoint : ∀ t, t ≤ -b → ∀ x : Plane, 0 ≤ x.1 →
      Tendsto (fun n => circulation (F n) (t, x)) atTop (𝓝 0))
    {K : Set (ℝ × CIVPotentialLift.LiftSpace)} (hK : IsCompact K)
    (hKt : ∀ p ∈ K, p.1 ≤ -b) {C L : ℝ} (hC : 0 ≤ C)
    (hL : ∀ p ∈ K, ‖p.2.1‖ ≤ L)
    (hmatch : ∀ n p, p ∈ K → ∀ ρ ∈ Icc 0 L,
      f n =ᶠ[𝓝 (p.1, (ρ, p.2.2))] profileSwirl (F n))
    (hb : ∀ n p, p ∈ K → ∀ ρ ∈ Icc 0 L,
      |directional (spaceDirection 0) (f n) (p.1, (ρ, p.2.2))| ≤ C)
    {Φ : ℝ × CIVPotentialLift.LiftSpace → ℝ} (hΦ : ContDiff ℝ ∞ Φ) :
    (∀ n, IntegrableOn (CIVScalarSourceLimit.swirlPairing (F n) Φ) K) ∧
    Tendsto (fun n => ∫ p in K, CIVScalarSourceLimit.swirlPairing (F n) Φ p) atTop (𝓝 0) := by
  apply CIVCirculationLimit.swirl_pairing_tendsto_zero_of_plane_circulation
    hF hpoint hK hKt ⟨C ^ 2, sq_nonneg C⟩ _ hΦ
  intro n p hp
  exact lifted_sq_le_of_swirl_germs (hF n) hC p.2 (hL p hp) (hmatch n p hp) (hb n p hp)

end Mettapedia.FluidDynamics.NavierStokes.CIVSwirlAxisBound
