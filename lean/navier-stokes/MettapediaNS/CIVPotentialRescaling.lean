import MettapediaNS.CIVAxisymmetricVorticity
import MettapediaNS.CIVSwirlRescaling

/-!
# The actual potential-vorticity equation under the anisotropic zoom

This is the chain rule in CIV, arXiv:2609.20803v2, equations (4.7)--(4.8),
using the smooth coordinate `s = r²/2`. Time and `s` are multiplied by
`ℓ²`, while the axial coordinate is multiplied by `ℓ/δ`. The normalized
profiles are `ℓ² B`, `ℓ² δ F`, `ℓ δ U` and `ℓ³ δ Q`.

The rescaled potential vorticity is `-δ² ∂Z B̃ - ∂s Ũ`: it is not the
ordinary potential vorticity of the rescaled velocity. Radial diffusion
retains coefficient one and axial diffusion has coefficient `δ²`.
The exact residual identity retains the force at viscosity one, rather
than assuming an independent equation for the rescaled scalar. The source
is identified with the existing lifted swirl source almost everywhere;
their assigned values on the axis may differ.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVPotentialRescaling

open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint partialS partialZ profilePoint)
open _root_.NavierStokes.AxisymmetricResidual
open _root_.NavierStokes.ProblemStatement
open CIVAxisymmetricVorticity CIVPartialDiffusion
open MeasureTheory
open scoped ContDiff Topology

attribute [local fun_prop] directional_smooth

private abbrev dt : ProfilePoint := (1, (0, 0))
private abbrev ds : ProfilePoint := (0, (1, 0))
private abbrev dz : ProfilePoint := (0, (0, 1))

/-- The anisotropic sample in time, radial energy and axial position. -/
def sample (ℓ δ c : ℝ) (p : ProfilePoint) : ProfilePoint :=
  (ℓ ^ 2 * p.1, (ℓ ^ 2 * p.2.1, c + ℓ / δ * p.2.2))

/-- A fixed amplitude multiplying the sampled original profile. -/
def scaledProfile (ℓ δ c a : ℝ) (f : Profile) : Profile := fun p => a * f (sample ℓ δ c p)

private def sampleLinear (ℓ δ : ℝ) : ProfilePoint →L[ℝ] ProfilePoint :=
  ((ℓ ^ 2) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    (((ℓ ^ 2) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      ((ℓ / δ) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))

private theorem sample_hasFDerivAt (ℓ δ c : ℝ) (p : ProfilePoint) :
    HasFDerivAt (sample ℓ δ c) (sampleLinear ℓ δ) p := by
  have ht := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul (ℓ ^ 2)
  have hs := ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).fst).const_mul (ℓ ^ 2)
  have hz := (((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).snd).const_mul (ℓ / δ)).const_add c
  exact ht.prodMk (hs.prodMk hz)

private theorem d_scaled {f : Profile} (hf : ContDiff ℝ ∞ f)
    (ℓ δ c a : ℝ) (v p : ProfilePoint) :
    directional v (scaledProfile ℓ δ c a f) p =
      a * fderiv ℝ f (sample ℓ δ c p) (sampleLinear ℓ δ v) := by
  have h := (((hf.differentiable (by simp) (sample ℓ δ c p)).hasFDerivAt).comp p
    (sample_hasFDerivAt ℓ δ c p)).const_mul a
  exact congrArg (fun L => L v) h.fderiv

/-- Time differentiation of the actual sampled profile retains its
amplitude and the common squared time scale. -/
theorem dt_scaled {f : Profile} (hf : ContDiff ℝ ∞ f) (ℓ δ c a : ℝ) :
    partialT (scaledProfile ℓ δ c a f) = scaledProfile ℓ δ c (a * ℓ ^ 2) (partialT f) := by
  funext p
  rw [show partialT = directional dt from rfl, d_scaled hf]
  have he : sampleLinear ℓ δ dt = (ℓ ^ 2) • dt := by
    simp [sampleLinear, dt, Prod.smul_mk, smul_eq_mul]
  rw [he, ContinuousLinearMap.map_smul]
  simp [scaledProfile, directional, dt, smul_eq_mul]
  ring

/-- The radial-energy derivative of the actual anisotropically sampled
profile retains its amplitude and squared radial scale. -/
theorem ds_scaled {f : Profile} (hf : ContDiff ℝ ∞ f) (ℓ δ c a : ℝ) :
    partialS (scaledProfile ℓ δ c a f) = scaledProfile ℓ δ c (a * ℓ ^ 2) (partialS f) := by
  funext p
  rw [show partialS = directional ds from rfl, d_scaled hf]
  have he : sampleLinear ℓ δ ds = (ℓ ^ 2) • ds := by
    simp [sampleLinear, ds, Prod.smul_mk, smul_eq_mul]
  rw [he, ContinuousLinearMap.map_smul]
  simp [scaledProfile, directional, ds, smul_eq_mul]
  ring

/-- The axial derivative of the sampled profile retains the actual
axial scale, including its anisotropy parameter. -/
theorem dz_scaled {f : Profile} (hf : ContDiff ℝ ∞ f) (ℓ δ c a : ℝ) :
    partialZ (scaledProfile ℓ δ c a f) = scaledProfile ℓ δ c (a * (ℓ / δ)) (partialZ f) := by
  funext p
  rw [show partialZ = directional dz from rfl, d_scaled hf]
  have he : sampleLinear ℓ δ dz = (ℓ / δ) • dz := by
    simp [sampleLinear, dz, Prod.smul_mk, smul_eq_mul]
  rw [he, ContinuousLinearMap.map_smul]
  simp [scaledProfile, directional, dz, smul_eq_mul]
  ring

/-- The correct weighted vorticity relation after changing the axial scale. -/
theorem rescaled_potentialVorticity {B U : Profile}
    (hB : ContDiff ℝ ∞ B) (hU : ContDiff ℝ ∞ U)
    (ℓ δ c : ℝ) (hδ : δ ≠ 0) (p : ProfilePoint) :
    scaledProfile ℓ δ c (ℓ ^ 3 * δ) (potentialVorticity B U) p =
      -δ ^ 2 * partialZ (scaledProfile ℓ δ c (ℓ ^ 2) B) p -
        partialS (scaledProfile ℓ δ c (ℓ * δ) U) p := by
  rw [dz_scaled hB, ds_scaled hU]
  dsimp [scaledProfile, potentialVorticity]
  field_simp

/-- Physical incompressibility scales by the common time factor. -/
theorem rescaled_profileDivergence {B U : Profile}
    (hB : ContDiff ℝ ∞ B) (hU : ContDiff ℝ ∞ U)
    (ℓ δ c : ℝ) (hδ : δ ≠ 0) (p : ProfilePoint) :
    profileDivergence (scaledProfile ℓ δ c (ℓ ^ 2) B)
      (scaledProfile ℓ δ c (ℓ * δ) U) p =
        ℓ ^ 2 * profileDivergence B U (sample ℓ δ c p) := by
  unfold profileDivergence
  rw [dz_scaled hU, ds_scaled hB]
  dsimp [scaledProfile, sample]
  field_simp

/-- Scalar equation with the surviving radial diffusion and the reduced
axial diffusion. The swirl source is the axial derivative of `F²`. -/
def anisotropicResidual (δ : ℝ) (B F U Q : Profile) : Profile := fun p =>
  partialT Q p - 2 * p.2.1 * B p * partialS Q p + U p * partialZ Q p -
    (2 * p.2.1 * partialS (partialS Q) p + 4 * partialS Q p +
      δ ^ 2 * partialZ (partialZ Q) p) - partialZ (fun y => F y ^ 2) p

/-- Exact scaling of the complete potential-vorticity residual. -/
theorem rescaled_potentialResidual {B F U : Profile}
    (hB : ContDiff ℝ ∞ B) (hF : ContDiff ℝ ∞ F) (hU : ContDiff ℝ ∞ U)
    (ℓ δ c : ℝ) (hδ : δ ≠ 0) (p : ProfilePoint) :
    anisotropicResidual δ (scaledProfile ℓ δ c (ℓ ^ 2) B)
      (scaledProfile ℓ δ c (ℓ ^ 2 * δ) F)
      (scaledProfile ℓ δ c (ℓ * δ) U)
      (scaledProfile ℓ δ c (ℓ ^ 3 * δ) (potentialVorticity B U)) p =
        ℓ ^ 5 * δ * potentialResidual B F U (sample ℓ δ c p) := by
  change ProfilePoint → ℝ at B F U
  have hQ : ContDiff ℝ ∞ (potentialVorticity B U) := by
    unfold potentialVorticity partialZ partialS
    change ContDiff ℝ ∞ (fun p => -directional dz B p - directional ds U p)
    fun_prop
  have hsQ : ContDiff ℝ ∞ (partialS (potentialVorticity B U)) := directional_smooth hQ ds
  have hzQ : ContDiff ℝ ∞ (partialZ (potentialVorticity B U)) := directional_smooth hQ dz
  have hF2 : ContDiff ℝ ∞ (fun p => F p ^ 2) := hF.pow 2
  have hsource : (fun y => scaledProfile ℓ δ c (ℓ ^ 2 * δ) F y ^ 2) =
      scaledProfile ℓ δ c ((ℓ ^ 2 * δ) ^ 2) (fun y => F y ^ 2) := by
    funext y
    simp [scaledProfile, mul_pow]
  unfold anisotropicResidual
  rw [hsource, dt_scaled hQ, ds_scaled hQ, dz_scaled hQ,
    ds_scaled hsQ, dz_scaled hzQ, dz_scaled hF2]
  dsimp [scaledProfile, potentialResidual, laplaceWeighted, sample]
  field_simp

/-- An actual unforced incompressible NS slice supplies the normalized
potential-vorticity equation, including at the axis. The original
Cartesian equation is used at the sampled time `ℓ² t`. -/
theorem rescaled_unforced_equation {B F U P : Profile}
    (hB : ContDiff ℝ ∞ B) (hF : ContDiff ℝ ∞ F)
    (hU : ContDiff ℝ ∞ U) (hP : ContDiff ℝ ∞ P)
    (ℓ δ c t s z : ℝ) (hδ : δ ≠ 0) (hs : 0 ≤ s)
    (hdiv : ∀ x, spatialDivergence (velocity B F U) (ℓ ^ 2 * t) x = 0)
    (heq : ∀ x, navierStokesResidual (velocity B F U) (pressure P) (ℓ ^ 2 * t) x = 0) :
    anisotropicResidual δ (scaledProfile ℓ δ c (ℓ ^ 2) B)
      (scaledProfile ℓ δ c (ℓ ^ 2 * δ) F)
      (scaledProfile ℓ δ c (ℓ * δ) U)
      (scaledProfile ℓ δ c (ℓ ^ 3 * δ) (potentialVorticity B U)) (t, (s, z)) = 0 := by
  rw [rescaled_potentialResidual hB hF hU ℓ δ c hδ]
  have h := potential_residual_unforced_nonneg hB hF hU hP
    (ℓ ^ 2 * t) (ℓ ^ 2 * s) (c + ℓ / δ * z) (mul_nonneg (sq_nonneg ℓ) hs) hdiv heq
  simp only [sample, h, mul_zero]

/-- Azimuthal velocity supplied by an original smooth-axis profile. -/
def swirlOfProfile (F : Profile) (r z t : ℝ) : ℝ := r * F (t, (r ^ 2 / 2, z))

/-- The normalization used in the PDE is the normalization already used
by the circulation and lifted-source estimates. -/
theorem rescaled_swirl_eq_profile (F : Profile) {ε : ℝ} (hε : 0 < ε)
    (h c t z R : ℝ) :
    CIVSwirlRescaling.rescaledSwirl (swirlOfProfile F) ε h c (t, z) R =
      R * scaledProfile (ε ^ (1 / 2 : ℝ)) (ε ^ h) c
        ((ε ^ (1 / 2 : ℝ)) ^ 2 * ε ^ h) F (t, (R ^ 2 / 2, z)) := by
  have hl : (ε ^ (1 / 2 : ℝ)) ^ 2 = ε := by
    simpa using Real.rpow_inv_natCast_pow hε.le (by decide : (2 : ℕ) ≠ 0)
  dsimp [CIVSwirlRescaling.rescaledSwirl, CIVSwirlRescaling.sampledSwirl,
    swirlOfProfile, scaledProfile, sample]
  simp only [Real.rpow_add hε, Real.rpow_sub hε, mul_pow, hl]
  have hp : ε * R ^ 2 / 2 = ε * (R ^ 2 / 2) := by ring
  rw [hp]
  calc
    _ = R * ((ε ^ (1 / 2 : ℝ)) ^ 2 * ε ^ h) *
        F (ε * t, (ε * (R ^ 2 / 2), c + ε ^ (1 / 2 : ℝ) / ε ^ h * z)) := by ring
    _ = _ := by rw [hl]; ring

/-- Away from the axis, the normalized smooth-profile source and the
previous lifted source are exactly the same function. -/
theorem lifted_source_eq_profile_sq {E : Type*} [NormedAddCommGroup E]
    (F : Profile) {ε : ℝ} (hε : 0 < ε) (h c t z : ℝ) (x : E) (hx : x ≠ 0) :
    CIVLiftedSwirlSource.liftedSource
      (CIVSwirlRescaling.rescaledSwirl (swirlOfProfile F) ε h c (t, z)) x =
      (scaledProfile (ε ^ (1 / 2 : ℝ)) (ε ^ h) c
        ((ε ^ (1 / 2 : ℝ)) ^ 2 * ε ^ h) F (t, (‖x‖ ^ 2 / 2, z))) ^ 2 := by
  unfold CIVLiftedSwirlSource.liftedSource
  rw [rescaled_swirl_eq_profile F hε]
  rw [mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hx)]

/-- The source equality needed in weak integrals includes the axis as
an almost-everywhere statement. It does not equate two assigned axis values. -/
theorem lifted_source_ae_eq_profile_sq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (F : Profile) {ε : ℝ} (hε : 0 < ε) (h c t z : ℝ) :
    CIVLiftedSwirlSource.liftedSource
      (CIVSwirlRescaling.rescaledSwirl (swirlOfProfile F) ε h c (t, z))
      =ᶠ[ae μ] (fun x => (scaledProfile (ε ^ (1 / 2 : ℝ)) (ε ^ h) c
        ((ε ^ (1 / 2 : ℝ)) ^ 2 * ε ^ h) F (t, (‖x‖ ^ 2 / 2, z))) ^ 2) := by
  filter_upwards [μ.ae_ne 0] with x hx
  exact lifted_source_eq_profile_sq F hε h c t z x hx

end Mettapedia.FluidDynamics.NavierStokes.CIVPotentialRescaling
