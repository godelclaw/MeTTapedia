import MettapediaNS.CIVActualCirculation

/-!
# Normalization of actual meridian circulation

The same raw component sampling normalizes circulation, both drift
components and the actual torque. A Cartesian force amplitude bounds
the normalized source by `delta * K * R`. No force derivative or global
radial-energy profile is introduced.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVRawCirculationRescaling

open Set Filter Function MeasureTheory
open _root_.NavierStokes.ProblemStatement
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint)
open _root_.NavierStokes.AxisymmetricResidual (pack)
open CIVComponentRescaling CIVPartialDiffusion CIVCirculation CIVActualCirculation
open SwirlBudget
open scoped Topology ContDiff

theorem sample_smooth (ℓ δ c : ℝ) : ContDiff ℝ ∞ (sample ℓ δ c) := by
  unfold sample
  fun_prop

theorem scaled_smooth {f : Profile} (hf : ContDiff ℝ ∞ f) (ℓ δ c a : ℝ) :
    ContDiff ℝ ∞ (scaled ℓ δ c a f) := contDiff_const.mul (hf.comp (sample_smooth ℓ δ c))

theorem directional_space {f : Profile} (hf : Differentiable ℝ f) (p : ProfilePoint) (v : Plane) :
    directional (0, v) f p = fderiv ℝ (fun y => f (p.1, y)) p.2 v := by
  have hc : HasFDerivAt (fun y : Plane => (p.1, y)) (ContinuousLinearMap.inr ℝ ℝ Plane) p.2 :=
    hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2
  have hh := ((hf (p.1, p.2)).hasFDerivAt.comp p.2 hc).fderiv
  have he := congrArg (fun L : Plane →L[ℝ] ℝ => L v) hh
  simpa only [directional, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    Function.comp_def, Prod.eta] using he.symm

theorem second_directional_space {f : Profile} (hf : ContDiff ℝ ∞ f) (p : ProfilePoint) (v : Plane) :
    directional (0, v) (directional (0, v) f) p =
      fderiv ℝ (fun y => fderiv ℝ (fun z => f (p.1, z)) y v) p.2 v := by
  rw [directional_space ((directional_smooth hf (0, v)).differentiable (by simp))]
  have he : (fun y => directional (0, v) f (p.1, y)) =
      fun y => fderiv ℝ (fun z => f (p.1, z)) y v :=
    funext fun y => directional_space (hf.differentiable (by simp)) (p.1, y) v
  rw [he]

theorem deriv_time_eq_directional {f : Profile} (hf : Differentiable ℝ f) (p : ProfilePoint) :
    deriv (fun t => f (t, p.2)) p.1 = directional (1, (0, 0)) f p := by
  have hh := (hf p).hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  exact hh.deriv

theorem directional_time_scaled {f : Profile} (hf : ContDiff ℝ ∞ f)
    (ℓ δ c a : ℝ) (p : ProfilePoint) :
    directional (1, (0, 0)) (scaled ℓ δ c a f) p =
      a * ℓ ^ 2 * directional (1, (0, 0)) f (sample ℓ δ c p) := by
  have hc : HasDerivAt (fun t => sample ℓ δ c (t, p.2))
      (ℓ ^ 2 • ((1, (0, 0)) : ProfilePoint)) p.1 := by
    convert! (((hasDerivAt_id p.1).mul_const (ℓ ^ 2)).prodMk
      (hasDerivAt_const p.1 (ℓ * p.2.1, c + ℓ / δ * p.2.2))) using 1 <;>
      simp [sample, Prod.smul_mk, smul_eq_mul, mul_comm]
  have hh := ((hf.differentiable (by simp) (sample ℓ δ c p)).hasFDerivAt.comp_hasDerivAt p.1 hc).const_mul a
  rw [← deriv_time_eq_directional ((scaled_smooth hf ℓ δ c a).differentiable (by simp)) p]
  change deriv (fun t => a * f (sample ℓ δ c (t, p.2))) p.1 = _
  have hd : deriv (fun t => a * f (sample ℓ δ c (t, p.2))) p.1 =
      a * fderiv ℝ f (sample ℓ δ c p) (ℓ ^ 2 • ((1, (0, 0)) : ProfilePoint)) := by
    simpa only [Function.comp_def] using hh.deriv
  rw [hd, map_smul]
  simp only [directional, smul_eq_mul, mul_assoc]

theorem operator_eq_directional {J : Profile} (hJ : ContDiff ℝ ∞ J)
    (δ : ℝ) (V W : Profile) (t : ℝ) (x : Plane) :
    operator δ V W J t x = directional (1, (0, 0)) J (t, x) +
      (V (t, x) + 1 / x.1) * directional (spaceDirection 0) J (t, x) +
      W (t, x) * directional (spaceDirection 1) J (t, x) -
      directional (spaceDirection 0) (directional (spaceDirection 0) J) (t, x) -
      δ ^ 2 * directional (spaceDirection 1) (directional (spaceDirection 1) J) (t, x) := by
  have hR := directional_space (hJ.differentiable (by simp)) (t, x) (1, 0)
  have hZ := directional_space (hJ.differentiable (by simp)) (t, x) (0, 1)
  have hRR := second_directional_space hJ (t, x) (1, 0)
  have hZZ := second_directional_space hJ (t, x) (0, 1)
  unfold operator
  rw [← hR, ← hZ, ← hRR, ← hZZ, deriv_time_eq_directional (hJ.differentiable (by simp)) (t, x)]
  rfl

/-- The anisotropic scaling uses the same actual scalar and drift.
Its curvature term scales with the physical radius `ell * R`. -/
theorem operator_scaled {J : Profile} (hJ : ContDiff ℝ ∞ J) (V W : Profile)
    {ℓ δ c : ℝ} (hℓ : ℓ ≠ 0) (hδ : δ ≠ 0) (t : ℝ) (x : Plane) (hx : x.1 ≠ 0) :
    operator δ (scaled ℓ δ c ℓ V) (scaled ℓ δ c (ℓ * δ) W) (scaled ℓ δ c δ J) t x =
      δ * ℓ ^ 2 * operator 1 V W J (sample ℓ δ c (t, x)).1 (sample ℓ δ c (t, x)).2 := by
  rw [operator_eq_directional (scaled_smooth hJ ℓ δ c δ),
    second_directional_scaled ((hJ.of_le (by simp)).contDiffAt) 0 0,
    second_directional_scaled ((hJ.of_le (by simp)).contDiffAt) 1 1,
    directional_scaled (hJ.differentiable (by simp) _) 0,
    directional_scaled (hJ.differentiable (by simp) _) 1,
    directional_time_scaled hJ, operator_eq_directional hJ]
  norm_num [scaled, sample, spaceScale]
  field_simp

def normalizedCirculation (v : VelocityField) (ℓ δ c : ℝ) : Profile :=
  scaled ℓ δ c δ (actualCirculation v)

/-- Normalized circulation is `R` times the SAME normalized swirl. -/
theorem normalizedCirculation_eq (v : VelocityField) (ℓ δ c : ℝ) (p : ProfilePoint) :
    normalizedCirculation v ℓ δ c p = p.2.1 * scaled ℓ δ c (ℓ * δ) (component v 1) p := by
  simp only [normalizedCirculation, scaled, actualCirculation_eq_component, sample]
  ring

theorem normalizedCirculation_smooth {v : VelocityField} (hv : ContDiff ℝ ∞ v) (ℓ δ c : ℝ) :
    ContDiff ℝ ∞ (normalizedCirculation v ℓ δ c) :=
  scaled_smooth (actualCirculation_smooth hv) ℓ δ c δ

theorem normalizedCirculation_axis (v : VelocityField) (ℓ δ c t z : ℝ) :
    normalizedCirculation v ℓ δ c (t, (0, z)) = 0 := by
  simp [normalizedCirculation_eq]

/-- The literal Cartesian mean momentum becomes its normalized torque
equation. All observations refer to the same velocity and force. -/
theorem operator_normalizedCirculation {v : VelocityField} {p : PressureField} {F : VelocityField}
    (hv : ContDiff ℝ ∞ v) (hrot : ∀ t, AxisymmetricVelocity v t)
    (hpr : ∀ t, AxisymmetricPressure p t) (hp : ∀ t, Differentiable ℝ (fun y => p (t, y)))
    {ℓ δ c : ℝ} (hℓ : ℓ ≠ 0) (hδ : δ ≠ 0) (t : ℝ) (x : Plane) (hx : x.1 ≠ 0)
    (heq : navierStokesResidual v p (ℓ ^ 2 * t) (physicalSample ℓ δ c x) =
      F (ℓ ^ 2 * t, physicalSample ℓ δ c x)) :
    operator δ (scaled ℓ δ c ℓ (component v 0))
      (scaled ℓ δ c (ℓ * δ) (component v 2)) (normalizedCirculation v ℓ δ c) t x =
      δ * ℓ ^ 3 * x.1 * F (ℓ ^ 2 * t, physicalSample ℓ δ c x) 1 := by
  let s := sample ℓ δ c (t, x)
  have hs : navierStokesResidual v p s.1 (meridian s.2) = F (s.1, meridian s.2) := heq
  have hx' : s.2.1 ≠ 0 := mul_ne_zero hℓ hx
  have hraw : operator 1 (component v 0) (component v 2) (actualCirculation v) s.1 s.2 =
      torque F s.1 (meridian s.2) :=
    operator_actualCirculation hv (hrot s.1) (hpr s.1) (hp s.1) hx' hs
  rw [normalizedCirculation, operator_scaled (actualCirculation_smooth hv) _ _ hℓ hδ t x hx,
    hraw]
  simp [torque, meridian, s, sample, physicalSample, pack, coordinateVector]
  ring

theorem normalized_torque_bound {F : VelocityField} {ℓ δ c K : ℝ}
    (hℓ : 0 ≤ ℓ) (hδ : 0 ≤ δ) (t : ℝ) (x : Plane) (hx : 0 ≤ x.1)
    (hf : ℓ ^ 3 * ‖F (ℓ ^ 2 * t, physicalSample ℓ δ c x)‖ ≤ K) :
    |δ * ℓ ^ 3 * x.1 * F (ℓ ^ 2 * t, physicalSample ℓ δ c x) 1| ≤ δ * K * x.1 := by
  have hcoord : |F (ℓ ^ 2 * t, physicalSample ℓ δ c x) 1| ≤
      ‖F (ℓ ^ 2 * t, physicalSample ℓ δ c x)‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le
      (F (ℓ ^ 2 * t, physicalSample ℓ δ c x)) 1
  have hh := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hcoord (pow_nonneg hℓ 3)).trans hf) (mul_nonneg hδ hx)
  simp only [abs_mul, abs_pow, abs_of_nonneg hℓ, abs_of_nonneg hδ, abs_of_nonneg hx]
  nlinarith [hh]

end Mettapedia.FluidDynamics.NavierStokes.CIVRawCirculationRescaling
