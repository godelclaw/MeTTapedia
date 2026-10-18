import MettapediaNS.CIVCurlForcePairing

/-!
# The weak force price uses the actual anisotropic curl normalization

The physical force is represented by cylindrical components
`(-r B, r F, U)`. Its normalized radial profile is `-ℓ⁴ B` and its
normalized axial profile is `ℓ³ δ U`, sampled at the same anisotropic
point as the velocity. Their weak source is exactly the original
azimuthal curl divided by radius, multiplied by `ℓ⁵ δ`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVCurlForceRescaling

open Set Filter Function MeasureTheory
open CIVPotentialLift CIVPotentialRescaling CIVAxisymmetricVorticity CIVCurlForcePairing
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint profilePoint)
open _root_.NavierStokes.AxisymmetricResidual (velocity pressure)
open _root_.NavierStokes.ProblemStatement (Space VelocityField spatialDivergence navierStokesResidual)
open _root_.NavierStokes.SpatialCurl (spatialCurl)
open scoped Topology ContDiff

/-- The normalized source keeps the actual radial sign and all scale
factors, rather than identifying it with an unscaled ordinary curl. -/
theorem normalized_source_eq_scaled_potential {B U : Profile}
    (hB : ContDiff ℝ ∞ B) (hU : ContDiff ℝ ∞ U)
    (ℓ δ c : ℝ) (hδ : δ ≠ 0) (t : ℝ) (y : LiftSpace) :
    normalizedForceSource δ
      (scaledProfile ℓ δ c (-(ℓ ^ 4)) B)
      (scaledProfile ℓ δ c (ℓ ^ 3 * δ) U) t y =
      ℓ ^ 5 * δ * potentialVorticity B U (sample ℓ δ c (profileAt t y)) := by
  unfold normalizedForceSource lift
  rw [dz_scaled hB, ds_scaled hU]
  dsimp [scaledProfile, potentialVorticity]
  field_simp [hδ]

/-- A locally identified actual Cartesian force has precisely this
normalized source. Only its spatial representation near the sampled
point is used; derivatives are not bounded independently. -/
theorem normalized_source_eq_actual_curl {B F U : Profile} {f : VelocityField}
    (hB : ContDiff ℝ ∞ B) (hF : ContDiff ℝ ∞ F) (hU : ContDiff ℝ ∞ U)
    (ℓ δ c : ℝ) (hδ : δ ≠ 0) (t : ℝ) (y : LiftSpace) (t0 : ℝ) (x : Space)
    (hx : profilePoint t0 x = sample ℓ δ c (profileAt t y))
    (haxis : (x 0) ^ 2 + (x 1) ^ 2 ≠ 0)
    (hforce : (fun z => f (t0, z)) =ᶠ[𝓝 x] (fun z => velocity B F U (t0, z))) :
    normalizedForceSource δ
      (scaledProfile ℓ δ c (-(ℓ ^ 4)) B)
      (scaledProfile ℓ δ c (ℓ ^ 3 * δ) U) t y =
      ℓ ^ 5 * δ * ((x 0 * spatialCurl f (t0, x) 1 - x 1 * spatialCurl f (t0, x) 0) /
        ((x 0) ^ 2 + (x 1) ^ 2)) := by
  rw [normalized_source_eq_scaled_potential hB hU ℓ δ c hδ, ← hx]
  have he := weighted_curl_velocity (t := t0) (x := x)
    (hB.differentiable (by simp) _) (hF.differentiable (by simp) _) (hU.differentiable (by simp) _)
  have hcurl : spatialCurl f (t0, x) = spatialCurl (velocity B F U) (t0, x) := by
    unfold spatialCurl _root_.NavierStokes.SpatialCurl.curl
    rw [hforce.fderiv_eq]
  rw [hcurl]
  rw [he, mul_div_cancel_left₀ _ haxis]

/-- The actual momentum residual and incompressibility at the sampled
Cartesian point produce the force identification used by the observation
consumer. No independent normalized scalar PDE is supplied. -/
theorem rescaled_residual_eq_force_source_at {B F U P Bf Ff Uf : Profile}
    (hB : ContDiff ℝ ∞ B) (hF : ContDiff ℝ ∞ F)
    (hU : ContDiff ℝ ∞ U) (hP : ContDiff ℝ ∞ P)
    (hBf : ContDiff ℝ ∞ Bf) (hFf : ContDiff ℝ ∞ Ff) (hUf : ContDiff ℝ ∞ Uf)
    (ℓ δ c : ℝ) (hδ : δ ≠ 0) (t : ℝ) (y : LiftSpace) (x : Space)
    (hx : profilePoint (ℓ ^ 2 * t) x = sample ℓ δ c (profileAt t y))
    (haxis : (x 0) ^ 2 + (x 1) ^ 2 ≠ 0)
    (hdiv : spatialDivergence (velocity B F U) (ℓ ^ 2 * t) x = 0)
    (hforce : (fun z => navierStokesResidual (velocity B F U) (pressure P) (ℓ ^ 2 * t) z)
      =ᶠ[𝓝 x] (fun z => velocity Bf Ff Uf (ℓ ^ 2 * t, z))) :
    lift (anisotropicResidual δ
      (scaledProfile ℓ δ c (ℓ ^ 2) B) (scaledProfile ℓ δ c (ℓ ^ 2 * δ) F)
      (scaledProfile ℓ δ c (ℓ * δ) U)
      (scaledProfile ℓ δ c (ℓ ^ 3 * δ) (potentialVorticity B U))) t y =
      normalizedForceSource δ (scaledProfile ℓ δ c (-(ℓ ^ 4)) Bf)
        (scaledProfile ℓ δ c (ℓ ^ 3 * δ) Uf) t y := by
  change anisotropicResidual δ _ _ _ _ (profileAt t y) = _
  rw [rescaled_potentialResidual hB hF hU ℓ δ c hδ,
    normalized_source_eq_scaled_potential hBf hUf ℓ δ c hδ, ← hx]
  have hr := potential_residual_eq_force_curl hB hF hU hP (ℓ ^ 2 * t) x haxis hdiv hforce
  have hf := weighted_curl_velocity (t := ℓ ^ 2 * t) (x := x)
    (hBf.differentiable (by simp) _) (hFf.differentiable (by simp) _) (hUf.differentiable (by simp) _)
  rw [hf, mul_div_cancel_left₀ _ haxis] at hr
  rw [hr]

/-- The actual Cartesian point of the anisotropic sample. -/
def forceSample (ℓ δ c : ℝ) (y : LiftSpace) : Space :=
  _root_.NavierStokes.AxisymmetricResidual.pack (ℓ * ‖y.1‖) 0 (c + ℓ / δ * y.2)

theorem profilePoint_forceSample (ℓ δ c t : ℝ) (y : LiftSpace) :
    profilePoint (ℓ ^ 2 * t) (forceSample ℓ δ c y) = sample ℓ δ c (profileAt t y) := by
  simp [profilePoint, forceSample, sample, profileAt, radialEnergy,
    _root_.NavierStokes.AxisymmetricFields.radialEnergy]
  ring

theorem forceSample_offAxis {ℓ δ c : ℝ} (hℓ : ℓ ≠ 0) {y : LiftSpace} (hy : 0 < ‖y.1‖) :
    ((forceSample ℓ δ c y) 0) ^ 2 + ((forceSample ℓ δ c y) 1) ^ 2 ≠ 0 := by
  simpa only [forceSample, _root_.NavierStokes.AxisymmetricResidual.pack_zero,
    _root_.NavierStokes.AxisymmetricResidual.pack_one,
    zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero] using
    pow_ne_zero 2 (mul_ne_zero hℓ (ne_of_gt hy))

/-- Local Cartesian momentum identities produce the almost-everywhere
force matching required by the actual observation consumer. The radial
axis is discarded only as the proved null set; no boundary force is
postulated there. -/
theorem rescaled_residual_eq_force_source_ae {B F U P Bf Ff Uf : Profile}
    (hB : ContDiff ℝ ∞ B) (hF : ContDiff ℝ ∞ F)
    (hU : ContDiff ℝ ∞ U) (hP : ContDiff ℝ ∞ P)
    (hBf : ContDiff ℝ ∞ Bf) (hFf : ContDiff ℝ ∞ Ff) (hUf : ContDiff ℝ ∞ Uf)
    (ℓ δ c : ℝ) (hℓ : ℓ ≠ 0) (hδ : δ ≠ 0) (t : ℝ) (K : Set LiftSpace)
    (hdiv : ∀ y ∈ K, 0 < ‖y.1‖ →
      spatialDivergence (velocity B F U) (ℓ ^ 2 * t) (forceSample ℓ δ c y) = 0)
    (hforce : ∀ y ∈ K, 0 < ‖y.1‖ →
      (fun z => navierStokesResidual (velocity B F U) (pressure P) (ℓ ^ 2 * t) z)
        =ᶠ[𝓝 (forceSample ℓ δ c y)] (fun z => velocity Bf Ff Uf (ℓ ^ 2 * t, z))) :
    ∀ᵐ y : LiftSpace, y ∈ K →
      lift (anisotropicResidual δ
        (scaledProfile ℓ δ c (ℓ ^ 2) B) (scaledProfile ℓ δ c (ℓ ^ 2 * δ) F)
        (scaledProfile ℓ δ c (ℓ * δ) U)
        (scaledProfile ℓ δ c (ℓ ^ 3 * δ) (potentialVorticity B U))) t y =
        normalizedForceSource δ (scaledProfile ℓ δ c (-(ℓ ^ 4)) Bf)
          (scaledProfile ℓ δ c (ℓ ^ 3 * δ) Uf) t y := by
  filter_upwards [ae_radius_pos] with y hy
  intro hyK
  exact rescaled_residual_eq_force_source_at hB hF hU hP hBf hFf hUf ℓ δ c hδ t y
    (forceSample ℓ δ c y) (profilePoint_forceSample ℓ δ c t y)
    (forceSample_offAxis hℓ hy) (hdiv y hyK hy) (hforce y hyK hy)

end Mettapedia.FluidDynamics.NavierStokes.CIVCurlForceRescaling
