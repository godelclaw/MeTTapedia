import MettapediaNS.CIVActualCurlForceLimit
import MettapediaNS.CIVRawPotentialRescaling
import MettapediaNS.CIVRawMeridionalCurl

/-!
# The receding-axis scalar as an actual density equation

Multiplication by the raw radius converts the potential scalar into
its numerator. Physical incompressibility supplies the density-form
cancellation. Keeping the smooth potential as the curvature flux avoids
extending division by radius across an axis outside the test region.
Translation preserves all genuine derivatives. The resulting diffusion
has radial coefficient one and axial coefficient delta squared.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVRecedingEquation

open Set Filter Function MeasureTheory
open _root_.NavierStokes.ProblemStatement
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint)
open CIVComponentRescaling CIVPartialDiffusion CIVCirculation CIVRawPotentialVorticity
open CIVRawCirculationRescaling
open CIVRawPotentialRescaling CIVRawCurlForce CIVRawMeridionalCurl
open CIVAngularEquation CIVAngularSmooth CIVRawScalarSources CIVActualMeanWeakEquation
open CIVActualCurlForceLimit
open scoped Topology ContDiff

private abbrev dt : ProfilePoint := (1, (0, 0))
private abbrev dr : ProfilePoint := spaceDirection 0
private abbrev dz : ProfilePoint := spaceDirection 1

def radiusProduct (f : Profile) : Profile := fun p => p.2.1 * f p

theorem radiusProduct_smooth {f : Profile} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (radiusProduct f) :=
  contDiff_snd.fst.mul hf

def radialFlux (V Q U : Profile) : Profile := fun p =>
  p.2.1 * (V p * Q p) - Q p + U p

def axialFlux (δ : ℝ) (W A B Q : Profile) : Profile := fun p =>
  p.2.1 * (W p * Q p - A p ^ 2 - δ ^ 2 * B p)

theorem radialFlux_smooth {V Q U : Profile}
    (hV : ContDiff ℝ ∞ V) (hQ : ContDiff ℝ ∞ Q) (hU : ContDiff ℝ ∞ U) :
    ContDiff ℝ ∞ (radialFlux V Q U) :=
  ((contDiff_snd.fst.mul (hV.mul hQ)).sub hQ).add hU

theorem axialFlux_smooth {W A B Q : Profile} (δ : ℝ)
    (hW : ContDiff ℝ ∞ W) (hA : ContDiff ℝ ∞ A)
    (hB : ContDiff ℝ ∞ B) (hQ : ContDiff ℝ ∞ Q) :
    ContDiff ℝ ∞ (axialFlux δ W A B Q) :=
  contDiff_snd.fst.mul (((hW.mul hQ).sub (hA.pow 2)).sub (contDiff_const.mul hB))

/-- All fluxes here are genuine scalar fields; this operator has no
assigned divergence or independent momentum equation. -/
def densityResidual (δ : ℝ) (Θ JR JZ : Profile) : Profile := fun p =>
  directional dt Θ p + directional dr JR p + directional dz JZ p -
    directional dr (directional dr Θ) p - δ ^ 2 * directional dz (directional dz Θ) p

private theorem d_add {f g : Profile} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (v : ProfilePoint) : directional v (fun p => f p + g p) =
      fun p => directional v f p + directional v g p := by
  funext p
  unfold directional
  rw [fderiv_fun_add (hf.differentiable (by simp) p) (hg.differentiable (by simp) p)]
  rfl

private theorem d_sub {f g : Profile} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (v : ProfilePoint) : directional v (fun p => f p - g p) =
      fun p => directional v f p - directional v g p := by
  funext p
  unfold directional
  rw [fderiv_fun_sub (hf.differentiable (by simp) p) (hg.differentiable (by simp) p)]
  rfl

private theorem d_mul {f g : Profile} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (v : ProfilePoint) : directional v (fun p => f p * g p) =
      fun p => directional v f p * g p + f p * directional v g p := by
  funext p
  unfold directional
  rw [fderiv_fun_mul (hf.differentiable (by simp) p) (hg.differentiable (by simp) p)]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

/-- The prelimit divergence correction is retained exactly. When the
physical meridional divergence is zero it cancels the stretching term. -/
theorem density_identity {V W A B U Q : Profile}
    (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W) (hA : ContDiff ℝ ∞ A)
    (hB : ContDiff ℝ ∞ B) (hU : ContDiff ℝ ∞ U) (hQ : ContDiff ℝ ∞ Q)
    (δ : ℝ) {p : ProfilePoint} (hR : p.2.1 ≠ 0) :
    densityResidual δ (radiusProduct Q) (radialFlux V Q U) (axialFlux δ W A B Q) p =
      p.2.1 * (potentialOperator δ V W A Q p - rawSource δ B U p +
        CIVActualMeridianMomentum.meridianDivergence V W p * Q p) := by
  have ht : directional dt (radiusProduct Q) p = p.2.1 * directional dt Q p := by
    unfold radiusProduct
    simpa only [radiusProduct, dt, zero_mul, zero_add] using congrFun (radial_product_derivative hQ dt) p
  have hrr : directional dr (directional dr (radiusProduct Q)) p =
      2 * directional dr Q p + p.2.1 * directional dr (directional dr Q) p := by
    unfold radiusProduct
    simpa only [radiusProduct, dr, spaceDirection, ite_true, mul_one] using congrFun (radial_product_second hQ dr) p
  have hzz : directional dz (directional dz (radiusProduct Q)) p =
      p.2.1 * directional dz (directional dz Q) p := by
    unfold radiusProduct
    simpa only [radiusProduct, dz, spaceDirection, show (1 : Fin 2) ≠ 0 by decide, ite_false, mul_zero,
      zero_mul, zero_add] using congrFun (radial_product_second hQ dz) p
  have hr : directional dr (radialFlux V Q U) p =
      V p * Q p + p.2.1 * (directional dr V p * Q p + V p * directional dr Q p) -
        directional dr Q p + directional dr U p := by
    unfold radialFlux
    have hRQ : ContDiff ℝ ∞ (fun p : ProfilePoint => p.2.1 * (V p * Q p)) :=
      contDiff_snd.fst.mul (hV.mul hQ)
    rw [d_add (hRQ.sub hQ) hU, d_sub hRQ hQ,
      radial_product_derivative (hV.mul hQ), d_mul hV hQ]
    simp only [dr, spaceDirection, ite_true, one_mul]
  have hz : directional dz (axialFlux δ W A B Q) p =
      p.2.1 * (directional dz W p * Q p + W p * directional dz Q p -
        directional dz (fun q => A q ^ 2) p - δ ^ 2 * directional dz B p) := by
    unfold axialFlux
    rw [radial_product_derivative (((hW.mul hQ).sub (hA.pow 2)).sub (contDiff_const.mul hB)),
      d_sub ((hW.mul hQ).sub (hA.pow 2)) (contDiff_const.mul hB),
      d_sub (hW.mul hQ) (hA.pow 2), d_mul hW hQ, directional_const_mul hB]
    simp only [dz, spaceDirection, show (1 : Fin 2) ≠ 0 by decide, ite_false, zero_mul, zero_add]
  unfold densityResidual
  rw [ht, hrr, hzz, hr, hz]
  unfold potentialOperator rawSource CIVActualMeridianMomentum.meridianDivergence
  field_simp
  ring

/-- Translation changes the radial origin but not the derivatives. -/
def translate (a : ℝ) (f : Profile) : Profile := fun p => f (p + (0, (a, 0)))

theorem translate_smooth {f : Profile} (hf : ContDiff ℝ ∞ f) (a : ℝ) :
    ContDiff ℝ ∞ (translate a f) := hf.comp (contDiff_id.add contDiff_const)

theorem directional_translate {f : Profile} (hf : ContDiff ℝ ∞ f) (a : ℝ) (v : ProfilePoint) :
    directional v (translate a f) = translate a (directional v f) := by
  funext p
  have hm := (hasFDerivAt_id (𝕜 := ℝ) p).add_const (0, (a, 0))
  have hd := (hf.differentiable (by simp) (p + (0, (a, 0)))).hasFDerivAt.comp p hm
  unfold translate directional
  simpa only [translate, directional, Function.comp_def, Function.id_def, ContinuousLinearMap.comp_id] using
    congrArg (fun L => L v) hd.fderiv

theorem densityResidual_translate {Θ JR JZ : Profile}
    (hΘ : ContDiff ℝ ∞ Θ) (hJR : ContDiff ℝ ∞ JR) (hJZ : ContDiff ℝ ∞ JZ)
    (δ a : ℝ) :
    densityResidual δ (translate a Θ) (translate a JR) (translate a JZ) =
      translate a (densityResidual δ Θ JR JZ) := by
  funext p
  unfold densityResidual
  rw [directional_translate hΘ, directional_translate hJR, directional_translate hJZ,
    directional_translate hΘ, directional_translate (directional_smooth hΘ _),
    directional_translate hΘ, directional_translate (directional_smooth hΘ _)]
  rfl

/-- The smooth actual mean and its own internally generated force
supply this density equation on their physical agreement region. -/
theorem actual_mean_density_equation {g : VelocityField} (hg : ContDiff ℝ ∞ g)
    {ℓ δ c : ℝ} (hℓ : ℓ ≠ 0) (hδ : δ ≠ 0) {p : ProfilePoint} (hR : p.2.1 ≠ 0)
    (hdiv : spatialDivergence (meanVelocity g) (ℓ ^ 2 * p.1) (physicalSample ℓ δ c p.2) = 0)
    (hforce : (fun y => navierStokesResidual (meanVelocity g)
      (meanPressure (CIVPressureGauge.canonicalPressure g)) (ℓ ^ 2 * p.1) y)
      =ᶠ[𝓝 (physicalSample ℓ δ c p.2)] (fun y => internalForce g (ℓ ^ 2 * p.1, y))) :
    let v := meanVelocity g
    let V := scaled ℓ δ c ℓ (component v 0)
    let W := scaled ℓ δ c (ℓ * δ) (component v 2)
    let Q := normalizedPotential v ℓ δ c
    let A := swirlCoefficient v ℓ δ c
    let B := radialForce (internalForce g) ℓ δ c
    let U := axialForce (internalForce g) ℓ δ c
    densityResidual δ (radiusProduct Q) (radialFlux V Q U) (axialFlux δ W A B Q) p = 0 := by
  dsimp only
  have hv := meanVelocity_contDiff hg
  have hrot : ∀ x : SpaceTime, ∀ θ, meanVelocity g (x.1, SwirlBudget.rot θ x.2) =
      SwirlBudget.rot θ (meanVelocity g x) := by
    intro x θ
    exact AveragedSwirl.meanVel_rot (hg.continuous.comp (continuous_const.prodMk continuous_id)) θ x.2
  have hF := internalForce_smooth hg
  have hFr := internalForce_equivariant hg
  rw [density_identity
    (V := scaled ℓ δ c ℓ (component (meanVelocity g) 0))
    (W := scaled ℓ δ c (ℓ * δ) (component (meanVelocity g) 2))
    (A := swirlCoefficient (meanVelocity g) ℓ δ c)
    (B := radialForce (internalForce g) ℓ δ c)
    (U := axialForce (internalForce g) ℓ δ c)
    (Q := normalizedPotential (meanVelocity g) ℓ δ c)
    (scaled_smooth (CIVMeridianProfiles.component_smooth hv 0) ℓ δ c ℓ)
    (scaled_smooth (CIVMeridianProfiles.component_smooth hv 2) ℓ δ c (ℓ * δ))
    (swirlCoefficient_smooth hv hrot hℓ)
    (scaled_smooth (CIVActualPotentialEquation.radialCoefficient_smooth hF hFr) ℓ δ c (ℓ ^ 4))
    (scaled_smooth (CIVMeridianProfiles.component_smooth hF 2) ℓ δ c (ℓ ^ 3 * δ))
    (normalizedPotential_smooth hv hrot ℓ δ c) δ hR]
  rw [potentialOperator_actual_mean hg hℓ hδ hR hdiv hforce,
    rawSource_eq_curl hF hFr hℓ hδ hR,
    normalized_meridianDivergence_eq_actual hv hrot hℓ hδ hR, hdiv]
  ring

end Mettapedia.FluidDynamics.NavierStokes.CIVRecedingEquation
