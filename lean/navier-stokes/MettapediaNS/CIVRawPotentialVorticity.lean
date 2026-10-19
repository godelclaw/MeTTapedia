import MettapediaNS.CIVRawCirculationRescaling
import MettapediaNS.CIVMeridianProfiles
import NavierStokes.SpatialCurl

/-!
# Actual potential vorticity in signed-radius coordinates

The scalar is constructed from the same radial and axial velocity
components. Its axis value is the genuine radial derivative of its odd
numerator. Full component C2 bounds control it without a radius-dependent
constant. The anisotropic zoom retains its actual amplitude `ell^3 * delta`,
including at the axis. No radial-energy representation is assumed.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVRawPotentialVorticity

open Set Filter Function MeasureTheory
open _root_.NavierStokes.ProblemStatement
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint projection)
open _root_.NavierStokes.SpatialCurl
open _root_.NavierStokes.AxisymmetricResidual (pack)
open CIVComponentRescaling CIVPartialDiffusion CIVSwirlAxisBound
open CIVSmoothAxisDivision CIVRawCirculationRescaling
open scoped Topology ContDiff

private def reflectRadius : ProfilePoint →L[ℝ] ProfilePoint :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((-(ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))

private theorem reflectRadius_apply (p : ProfilePoint) :
    reflectRadius p = (p.1, (-p.2.1, p.2.2)) := rfl

private theorem derivative_reflection {f : Profile} (hf : ContDiff ℝ ∞ f)
    {a : ℝ} (he : ∀ p : ProfilePoint, f (p.1, (-p.2.1, p.2.2)) = a * f p)
    (j : Fin 2) (p : ProfilePoint) :
    directional (spaceDirection j) f (p.1, (-p.2.1, p.2.2)) =
      (if j = 0 then -a else a) * directional (spaceDirection j) f p := by
  have hfun : (fun p => f (reflectRadius p)) = fun p => a * f p := funext he
  have hd := (hf.differentiable (by simp) (reflectRadius p)).hasFDerivAt.comp p
    reflectRadius.hasFDerivAt
  have hh := congrArg (fun L : ProfilePoint →L[ℝ] ℝ => L (spaceDirection j)) hd.fderiv
  simp only [Function.comp_def] at hh
  rw [hfun, fderiv_const_mul (hf.differentiable (by simp) p)] at hh
  fin_cases j
  · have hr : reflectRadius (spaceDirection 0) = -spaceDirection 0 := by
      ext <;> simp [reflectRadius, spaceDirection]
    change a * fderiv ℝ f p (spaceDirection 0) =
      fderiv ℝ f (reflectRadius p) (reflectRadius (spaceDirection 0)) at hh
    rw [hr, map_neg] at hh
    change directional (spaceDirection 0) f (reflectRadius p) = _
    change a * directional (spaceDirection 0) f p =
      -directional (spaceDirection 0) f (reflectRadius p) at hh
    simpa using (by linarith :
      directional (spaceDirection 0) f (reflectRadius p) = -a * directional (spaceDirection 0) f p)
  · have hr : reflectRadius (spaceDirection 1) = spaceDirection 1 := by
      ext <;> simp [reflectRadius, spaceDirection]
    change a * fderiv ℝ f p (spaceDirection 1) =
      fderiv ℝ f (reflectRadius p) (reflectRadius (spaceDirection 1)) at hh
    rw [hr] at hh
    simpa [directional, reflectRadius_apply] using hh.symm

private theorem directional_sub {f g : Profile} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (v : ProfilePoint) (p : ProfilePoint) :
    directional v (fun q => f q - g q) p = directional v f p - directional v g p := by
  unfold directional
  rw [fderiv_fun_sub (hf.differentiable (by simp) p) (hg.differentiable (by simp) p)]
  rfl

/-- The anisotropic numerator uses the actual two velocity components. -/
def numerator (δ : ℝ) (V W : Profile) : Profile := fun p =>
  δ ^ 2 * directional (spaceDirection 1) V p - directional (spaceDirection 0) W p

/-- At zero radius the quotient is its actual radial derivative. -/
def scalar (δ : ℝ) (V W : Profile) : Profile := axisQuotient (numerator δ V W)

theorem numerator_smooth {V W : Profile} (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W)
    (δ : ℝ) : ContDiff ℝ ∞ (numerator δ V W) :=
  (contDiff_const.mul (directional_smooth hV _)).sub (directional_smooth hW _)

/-- A half-turn makes the numerator odd, with the correct sign of
the radial derivative of the even axial component. -/
theorem numerator_odd {V W : Profile} (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W)
    (hVo : ∀ p : ProfilePoint, V (p.1, (-p.2.1, p.2.2)) = -V p)
    (hWe : ∀ p : ProfilePoint, W (p.1, (-p.2.1, p.2.2)) = W p)
    (δ : ℝ) (p : ProfilePoint) :
    numerator δ V W (p.1, (-p.2.1, p.2.2)) = -numerator δ V W p := by
  have hv := derivative_reflection hV (a := -1) (by intro q; simpa using hVo q) 1 p
  have hw := derivative_reflection hW (a := 1) (by intro q; simpa using hWe q) 0 p
  simp only [Fin.reduceEq, ite_false, ite_true, one_mul, neg_mul] at hv hw
  simp only [numerator, hv, hw]
  ring

theorem numerator_axis {V W : Profile} (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W)
    (hVo : ∀ p : ProfilePoint, V (p.1, (-p.2.1, p.2.2)) = -V p)
    (hWe : ∀ p : ProfilePoint, W (p.1, (-p.2.1, p.2.2)) = W p)
    (δ t z : ℝ) : numerator δ V W (t, (0, z)) = 0 := by
  have hh := numerator_odd hV hW hVo hWe δ (t, (0, z))
  simp only [neg_zero] at hh
  linarith

theorem scalar_smooth {V W : Profile} (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W)
    (hVo : ∀ p : ProfilePoint, V (p.1, (-p.2.1, p.2.2)) = -V p)
    (hWe : ∀ p : ProfilePoint, W (p.1, (-p.2.1, p.2.2)) = W p) (δ : ℝ) :
    ContDiff ℝ ∞ (scalar δ V W) := by
  have he : quotientIntegral (numerator δ V W) = scalar δ V W :=
    funext (quotientIntegral_eq_axisQuotient (numerator_smooth hV hW δ)
      (numerator_axis hV hW hVo hWe δ))
  rw [← he]
  exact quotientIntegral_smooth (numerator_smooth hV hW δ)

theorem scalar_even {V W : Profile} (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W)
    (hVo : ∀ p : ProfilePoint, V (p.1, (-p.2.1, p.2.2)) = -V p)
    (hWe : ∀ p : ProfilePoint, W (p.1, (-p.2.1, p.2.2)) = W p)
    (δ : ℝ) (p : ProfilePoint) : scalar δ V W (p.1, (-p.2.1, p.2.2)) = scalar δ V W p := by
  unfold scalar
  rw [← quotientIntegral_eq_axisQuotient (numerator_smooth hV hW δ)
    (numerator_axis hV hW hVo hWe δ),
    ← quotientIntegral_eq_axisQuotient (numerator_smooth hV hW δ)
    (numerator_axis hV hW hVo hWe δ)]
  exact quotientIntegral_even (numerator_smooth hV hW δ) (numerator_odd hV hW hVo hWe δ) p

theorem radius_mul_scalar {V W : Profile} (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W)
    (hVo : ∀ p : ProfilePoint, V (p.1, (-p.2.1, p.2.2)) = -V p)
    (hWe : ∀ p : ProfilePoint, W (p.1, (-p.2.1, p.2.2)) = W p)
    (δ : ℝ) (p : ProfilePoint) : p.2.1 * scalar δ V W p = numerator δ V W p := by
  by_cases hR : p.2.1 = 0
  · have hp : p = (p.1, (0, p.2.2)) := by ext <;> simp [hR]
    rw [hp, numerator_axis hV hW hVo hWe]
    simp
  · simp only [scalar, axisQuotient, ite_eq_right hR]
    field_simp

theorem radial_numerator {V W : Profile} (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W)
    (δ : ℝ) (p : ProfilePoint) :
    directional (spaceDirection 0) (numerator δ V W) p =
      δ ^ 2 * directional (spaceDirection 0) (directional (spaceDirection 1) V) p -
        directional (spaceDirection 0) (directional (spaceDirection 0) W) p := by
  change directional (spaceDirection 0) (fun q => δ ^ 2 *
    directional (spaceDirection 1) V q - directional (spaceDirection 0) W q) p = _
  rw [directional_sub
    (contDiff_const.mul (directional_smooth hV _)) (directional_smooth hW _),
    directional_const_mul (directional_smooth hV _)]

/-- The second derivatives pay for division by radius on the entire
segment, including its axis. The principal constant is independent of L. -/
theorem scalar_abs_le {V W : Profile} (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W)
    (hVo : ∀ p : ProfilePoint, V (p.1, (-p.2.1, p.2.2)) = -V p)
    (hWe : ∀ p : ProfilePoint, W (p.1, (-p.2.1, p.2.2)) = W p)
    (δ : ℝ) {t z L R A B : ℝ} (hR : R ∈ Icc 0 L)
    (hVz : ∀ ρ ∈ Icc 0 L,
      |directional (spaceDirection 0) (directional (spaceDirection 1) V) (t, (ρ, z))| ≤ A)
    (hWr : ∀ ρ ∈ Icc 0 L,
      |directional (spaceDirection 0) (directional (spaceDirection 0) W) (t, (ρ, z))| ≤ B) :
    |scalar δ V W (t, (R, z))| ≤ δ ^ 2 * A + B := by
  apply abs_axisQuotient_le hR (numerator_axis hV hW hVo hWe δ t z)
    (fun _ _ => (numerator_smooth hV hW δ).differentiable (by simp) _)
  intro ρ hρ
  rw [radial_numerator hV hW]
  calc
    _ ≤ |δ ^ 2 * directional (spaceDirection 0) (directional (spaceDirection 1) V) (t, (ρ, z))| +
        |directional (spaceDirection 0) (directional (spaceDirection 0) W) (t, (ρ, z))| :=
      abs_sub _ _
    _ ≤ δ ^ 2 * A + B := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg δ)]
      exact add_le_add (mul_le_mul_of_nonneg_left (hVz ρ hρ) (sq_nonneg δ)) (hWr ρ hρ)

private theorem component_parity {v : VelocityField}
    (hrot : ∀ p : SpaceTime, ∀ θ, v (p.1, SwirlBudget.rot θ p.2) = SwirlBudget.rot θ (v p))
    (p : ProfilePoint) (i : Fin 3) :
    component v i (p.1, (-p.2.1, p.2.2)) =
      if i = 2 then component v i p else -component v i p :=
  CIVMeridianProfiles.component_reflection p i (hrot (CIVMeridianProfiles.meridianPoint p) Real.pi)

/-- The physical scalar is omega_theta/r, with the smooth actual axis value. -/
def actualPotential (v : VelocityField) : Profile := scalar 1 (component v 0) (component v 2)

theorem actualPotential_smooth {v : VelocityField} (hv : ContDiff ℝ ∞ v)
    (hrot : ∀ p : SpaceTime, ∀ θ, v (p.1, SwirlBudget.rot θ p.2) = SwirlBudget.rot θ (v p)) :
    ContDiff ℝ ∞ (actualPotential v) := by
  apply scalar_smooth (CIVMeridianProfiles.component_smooth hv 0)
    (CIVMeridianProfiles.component_smooth hv 2)
  · intro p; simpa using component_parity hrot p 0
  · intro p; simpa using component_parity hrot p 2

private theorem component_space_derivative {v : VelocityField} (hv : ContDiff ℝ ∞ v)
    (p : ProfilePoint) (i : Fin 3) (a : CIVCirculation.Plane) :
    directional (0, a) (component v i) p =
      (fderiv ℝ (fun y => v (p.1, y)) (CIVActualCirculation.meridian p.2)
        (CIVActualCirculation.meridian a)) i := by
  have hvd : Differentiable ℝ (fun y : Space => v (p.1, y)) :=
    (hv.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hgd : Differentiable ℝ (fun y : Space => v (p.1, y) i) :=
    (projection i).differentiable.comp hvd
  rw [directional_space ((CIVMeridianProfiles.component_smooth hv i).differentiable (by simp))]
  change fderiv ℝ (fun z => v (p.1, CIVActualCirculation.meridian z) i) p.2 a = _
  rw [CIVActualCirculation.fderiv_meridian hgd]
  have hd := ((projection i).hasFDerivAt.comp (CIVActualCirculation.meridian p.2)
    (hvd _).hasFDerivAt).fderiv
  change fderiv ℝ (fun y : Space => v (p.1, y) i) (CIVActualCirculation.meridian p.2) = _ at hd
  change fderiv ℝ (fun y => v (p.1, y) i) _ _ = _
  rw [hd]
  rfl

/-- This is the actual Cartesian azimuthal curl, not a formal jet. -/
theorem numerator_one_eq_curl {v : VelocityField} (hv : ContDiff ℝ ∞ v) (p : ProfilePoint) :
    numerator 1 (component v 0) (component v 2) p =
      spatialCurl v (CIVMeridianProfiles.meridianPoint p) 1 := by
  have h0 := component_space_derivative hv p 0 (0, 1)
  have h2 := component_space_derivative hv p 2 (1, 0)
  simp only [CIVActualCirculation.meridian, pack, zero_smul, one_smul, add_zero,
    zero_add] at h0 h2
  simp only [numerator, one_pow, one_mul, spaceDirection,
    show (1 : Fin 2) ≠ 0 by decide, ite_true, ite_false]
  rw [h0, h2]
  simp only [spatialCurl, curl, curlLinear_apply_one, CIVMeridianProfiles.meridianPoint,
    pack, zero_smul, add_zero]

/-- Off axis the smooth scalar is exactly omega_theta divided by r. -/
theorem actualPotential_eq_curl {v : VelocityField} (hv : ContDiff ℝ ∞ v)
    {p : ProfilePoint} (hp : p.2.1 ≠ 0) :
    actualPotential v p = spatialCurl v (CIVMeridianProfiles.meridianPoint p) 1 / p.2.1 := by
  simp only [actualPotential, scalar, axisQuotient, ite_eq_right hp, numerator_one_eq_curl hv]

/-- Axis values scale by the same genuine derivative as nonzero radii. -/
theorem axisQuotient_scaled {f : Profile} (hf : ContDiff ℝ ∞ f) {ℓ δ c a : ℝ}
    (hℓ : ℓ ≠ 0) (p : ProfilePoint) :
    axisQuotient (scaled ℓ δ c a f) p = scaled ℓ δ c (a * ℓ) (axisQuotient f) p := by
  by_cases hR : p.2.1 = 0
  · rw [axisQuotient, ite_eq_left hR, directional_scaled (hf.differentiable (by simp) _) 0]
    simp [scaled, axisQuotient, sample, hR, spaceScale]
  · simp only [axisQuotient, ite_eq_right hR, scaled, sample,
      ite_eq_right (mul_ne_zero hℓ hR)]
    field_simp

/-- Raw normalization of the numerator retains the axial scale. -/
theorem numerator_scaled {V W : Profile} (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W)
    {ℓ δ c : ℝ} (hδ : δ ≠ 0) :
    numerator δ (scaled ℓ δ c ℓ V) (scaled ℓ δ c (ℓ * δ) W) =
      scaled ℓ δ c (ℓ ^ 2 * δ) (numerator 1 V W) := by
  funext p
  rw [numerator, directional_scaled (hV.differentiable (by simp) _) 1,
    directional_scaled (hW.differentiable (by simp) _) 0]
  simp only [scaled, numerator, one_pow, one_mul, spaceScale,
    show (1 : Fin 2) ≠ 0 by decide, ite_false, ite_true]
  field_simp

/-- The normalized scalar has amplitude ell^3 delta everywhere,
including its actual axis trace. -/
theorem scalar_scaled {V W : Profile} (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W)
    {ℓ δ c : ℝ} (hℓ : ℓ ≠ 0) (hδ : δ ≠ 0) :
    scalar δ (scaled ℓ δ c ℓ V) (scaled ℓ δ c (ℓ * δ) W) =
      scaled ℓ δ c (ℓ ^ 3 * δ) (scalar 1 V W) := by
  funext p
  unfold scalar
  rw [numerator_scaled hV hW hδ, axisQuotient_scaled (numerator_smooth hV hW 1) hℓ]
  congr 1
  ring

/-- Both normalized components and this scalar come from one field. -/
def normalizedPotential (v : VelocityField) (ℓ δ c : ℝ) : Profile :=
  scalar δ (scaled ℓ δ c ℓ (component v 0)) (scaled ℓ δ c (ℓ * δ) (component v 2))

theorem normalizedPotential_eq_scaled {v : VelocityField} (hv : ContDiff ℝ ∞ v)
    {ℓ δ c : ℝ} (hℓ : ℓ ≠ 0) (hδ : δ ≠ 0) :
    normalizedPotential v ℓ δ c = scaled ℓ δ c (ℓ ^ 3 * δ) (actualPotential v) :=
  scalar_scaled (CIVMeridianProfiles.component_smooth hv 0)
    (CIVMeridianProfiles.component_smooth hv 2) hℓ hδ

private theorem scaled_parity {f : Profile} {a : ℝ}
    (he : ∀ p : ProfilePoint, f (p.1, (-p.2.1, p.2.2)) = a * f p)
    (ℓ δ c d : ℝ) (p : ProfilePoint) :
    scaled ℓ δ c d f (p.1, (-p.2.1, p.2.2)) = a * scaled ℓ δ c d f p := by
  have hh := he (sample ℓ δ c p)
  have hm : sample ℓ δ c (p.1, (-p.2.1, p.2.2)) =
      ((sample ℓ δ c p).1, (-(sample ℓ δ c p).2.1, (sample ℓ δ c p).2.2)) := by
    simp [sample]
  simp only [scaled, hm, hh]
  ring

theorem normalizedPotential_smooth {v : VelocityField} (hv : ContDiff ℝ ∞ v)
    (hrot : ∀ p : SpaceTime, ∀ θ, v (p.1, SwirlBudget.rot θ p.2) = SwirlBudget.rot θ (v p))
    (ℓ δ c : ℝ) : ContDiff ℝ ∞ (normalizedPotential v ℓ δ c) := by
  apply scalar_smooth
    (scaled_smooth (CIVMeridianProfiles.component_smooth hv 0) ℓ δ c ℓ)
    (scaled_smooth (CIVMeridianProfiles.component_smooth hv 2) ℓ δ c (ℓ * δ))
  · intro p
    simpa using scaled_parity (a := -1)
      (fun q => by simpa using component_parity hrot q 0) ℓ δ c ℓ p
  · intro p
    simpa using scaled_parity (a := 1)
      (fun q => by simpa using component_parity hrot q 2) ℓ δ c (ℓ * δ) p

/-- Actual normalized second derivatives bound potential vorticity
through the axis. No unknown higher derivative is paid here. -/
theorem normalizedPotential_abs_le {v : VelocityField} (hv : ContDiff ℝ ∞ v)
    (hrot : ∀ p : SpaceTime, ∀ θ, v (p.1, SwirlBudget.rot θ p.2) = SwirlBudget.rot θ (v p))
    (ℓ δ c : ℝ) {t z L R A B : ℝ} (hR : R ∈ Icc 0 L)
    (hVz : ∀ ρ ∈ Icc 0 L, |directional (spaceDirection 0) (directional (spaceDirection 1)
      (scaled ℓ δ c ℓ (component v 0))) (t, (ρ, z))| ≤ A)
    (hWr : ∀ ρ ∈ Icc 0 L, |directional (spaceDirection 0) (directional (spaceDirection 0)
      (scaled ℓ δ c (ℓ * δ) (component v 2))) (t, (ρ, z))| ≤ B) :
    |normalizedPotential v ℓ δ c (t, (R, z))| ≤ δ ^ 2 * A + B := by
  apply scalar_abs_le
    (scaled_smooth (CIVMeridianProfiles.component_smooth hv 0) ℓ δ c ℓ)
    (scaled_smooth (CIVMeridianProfiles.component_smooth hv 2) ℓ δ c (ℓ * δ)) _ _ δ hR hVz hWr
  · intro p
    simpa using scaled_parity (a := -1)
      (fun q => by simpa using component_parity hrot q 0) ℓ δ c ℓ p
  · intro p
    simpa using scaled_parity (a := 1)
      (fun q => by simpa using component_parity hrot q 2) ℓ δ c (ℓ * δ) p

end Mettapedia.FluidDynamics.NavierStokes.CIVRawPotentialVorticity
