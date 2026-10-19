import MettapediaNS.CIVRawPotentialVorticity

/-!
# Meridian momentum of the actual equivariant velocity

Differentiating the actual rotation-generator identity determines the
angular Hessian. The resulting radial and axial momentum equations,
including swirl and pressure, use genuine derivatives of the same
Cartesian field. They hold off the axis and require no representation
by globally smooth radial-energy profiles.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVActualMeridianMomentum

open Set Filter Function MeasureTheory
open _root_.NavierStokes.ProblemStatement
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint projection)
open _root_.NavierStokes.AxisymmetricResidual (pack)
open CIVComponentRescaling CIVPartialDiffusion CIVActualCirculation CIVRawCirculationRescaling
open CIVRawPotentialVorticity SwirlBudget
open scoped Topology ContDiff

private def angularLinear : Space →L[ℝ] Space :=
  (-(EuclideanSpace.proj 1 : Space →L[ℝ] ℝ)).smulRight (e 0) +
    (EuclideanSpace.proj 0 : Space →L[ℝ] ℝ).smulRight (e 1)

private theorem angularLinear_apply (y : Space) : angularLinear y = angular y := by
  ext i
  fin_cases i <;> simp [angularLinear, angular, e_apply]

/-- Differentiating the same rotation-generator identity retains the
angular derivative of the velocity itself. -/
theorem angular_second {v : VelocityField} (hv : ContDiff ℝ ∞ v) {t : ℝ}
    (hrot : AxisymmetricVelocity v t) (y a : Space) :
    fderiv ℝ (fderiv ℝ (fun z => v (t, z))) y a (angular y) +
      fderiv ℝ (fun z => v (t, z)) y (angular a) =
        angular (fderiv ℝ (fun z => v (t, z)) y a) := by
  let U : Space → Space := fun z => v (t, z)
  have hU : ContDiff ℝ ∞ U := hv.comp (contDiff_const.prodMk contDiff_id)
  have hD : ContDiff ℝ ∞ (fderiv ℝ U) := hU.fderiv_right (m := ∞) (by simp)
  have he : (fun z => fderiv ℝ U z (angularLinear z)) = fun z => angularLinear (U z) := by
    funext z
    simpa only [angularLinear_apply] using fderiv_angular_eq hrot (hU.differentiable (by simp) z)
  have hl := ((hD.differentiable (by simp) y).hasFDerivAt.clm_apply
    angularLinear.hasFDerivAt).fderiv
  have hr := (angularLinear.hasFDerivAt.comp y (hU.differentiable (by simp) y).hasFDerivAt).fderiv
  simp only [Function.comp_def] at hr
  have hh := congrArg (fun L : Space →L[ℝ] Space => L a) hl
  rw [he, hr] at hh
  simpa only [_root_.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, angularLinear_apply, add_comm] using hh.symm

/-- On the meridian, the angular second derivative is fixed by the
actual radial derivative and the angular derivative of the velocity. -/
theorem meridian_angular_second {v : VelocityField} (hv : ContDiff ℝ ∞ v) {t : ℝ}
    (hrot : AxisymmetricVelocity v t) (x : CIVCirculation.Plane) :
    x.1 • fderiv ℝ (fun y => fderiv ℝ (fun z => v (t, z)) y (e 1)) (meridian x) (e 1) =
      fderiv ℝ (fun z => v (t, z)) (meridian x) (e 0) +
        angular (fderiv ℝ (fun z => v (t, z)) (meridian x) (e 1)) := by
  have hh := angular_second hv hrot (meridian x) (e 1)
  have hU : ContDiff ℝ ∞ (fun z : Space => v (t, z)) :=
    hv.comp (contDiff_const.prodMk contDiff_id)
  have hd := ((hU.fderiv_right (m := ∞) (by simp)).differentiable (by simp) (meridian x)).hasFDerivAt
  have he := congrArg (fun L : Space →L[ℝ] Space => L (e 1))
    (hd.clm_apply (hasFDerivAt_const (e 1) (meridian x))).fderiv
  have hA : angular (meridian x) = x.1 • e 1 := by
    ext i
    fin_cases i <;> simp [angular, meridian, pack, e_apply]
  have hE : angular (e 1) = -e 0 := by
    ext i
    fin_cases i <;> simp [angular, e_apply]
  rw [hA, hE, map_smul, map_neg] at hh
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, _root_.zero_apply, map_zero, zero_add] at he
  rw [← he] at hh
  have hs : x.1 • fderiv ℝ (fun y => fderiv ℝ (fun z => v (t, z)) y (e 1)) (meridian x) (e 1) -
      fderiv ℝ (fun z => v (t, z)) (meridian x) (e 0) =
        angular (fderiv ℝ (fun z => v (t, z)) (meridian x) (e 1)) := by
    simpa only [sub_eq_add_neg] using hh
  exact (sub_eq_iff_eq_add.mp hs).trans (add_comm _ _)

private theorem coordinate_second {U : Space → Space} (hU : ContDiff ℝ ∞ U)
    (y a : Space) (i : Fin 3) :
    fderiv ℝ (fun z => fderiv ℝ (fun w => U w i) z a) y a =
      (fderiv ℝ (fun z => fderiv ℝ U z a) y a) i := by
  have he : (fun z => fderiv ℝ (fun w => U w i) z a) =
      fun z => (fderiv ℝ U z a) i := by
    funext z
    have hd := (hasFDerivAt_comp_coord (hU.differentiable (by simp) z) i).fderiv
    rw [hd]
    rfl
  rw [he]
  have hD : Differentiable ℝ (fun z => fderiv ℝ U z a) :=
    ((hU.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable (by simp)
  rw [(hasFDerivAt_comp_coord (hD y) i).fderiv]
  rfl

/-- Second raw meridian derivatives are actual Cartesian Hessian entries. -/
theorem component_space_second {v : VelocityField} (hv : ContDiff ℝ ∞ v)
    (p : ProfilePoint) (i : Fin 3) (a : CIVCirculation.Plane) :
    directional (0, a) (directional (0, a) (component v i)) p =
      (fderiv ℝ (fun y => fderiv ℝ (fun z => v (p.1, z)) y (meridian a))
        (meridian p.2) (meridian a)) i := by
  have hU : ContDiff ℝ ∞ (fun z : Space => v (p.1, z)) :=
    hv.comp (contDiff_const.prodMk contDiff_id)
  have hg : ContDiff ℝ ∞ (fun z : Space => v (p.1, z) i) := (projection i).contDiff.comp hU
  rw [second_directional_space (CIVMeridianProfiles.component_smooth hv i)]
  change fderiv ℝ (fun y => fderiv ℝ
    (fun z => v (p.1, meridian z) i) y a) p.2 a = _
  rw [second_meridian hg, coordinate_second hU]

theorem component_time {v : VelocityField} (hv : ContDiff ℝ ∞ v) (p : ProfilePoint) (i : Fin 3) :
    directional (1, (0, 0)) (component v i) p =
      temporalDerivative v p.1 (meridian p.2) i := by
  rw [← deriv_time_eq_directional ((CIVMeridianProfiles.component_smooth hv i).differentiable (by simp))]
  have hd : Differentiable ℝ (fun t : ℝ => v (t, meridian p.2)) :=
    (hv.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
  have hh := ((projection i).hasFDerivAt.comp p.1 (hd p.1).hasFDerivAt).hasDerivAt.deriv
  convert! hh using 1

def meridianPressure (p : PressureField) : Profile := fun q => p (CIVMeridianProfiles.meridianPoint q)

theorem meridianPressure_smooth {p : PressureField} (hp : ContDiff ℝ ∞ p) :
    ContDiff ℝ ∞ (meridianPressure p) := hp.comp CIVMeridianProfiles.meridianPoint_smooth

theorem meridianPressure_space {p : PressureField} (hp : ContDiff ℝ ∞ p)
    (q : ProfilePoint) (a : CIVCirculation.Plane) :
    directional (0, a) (meridianPressure p) q =
      fderiv ℝ (fun z => p (q.1, z)) (meridian q.2) (meridian a) := by
  rw [directional_space ((meridianPressure_smooth hp).differentiable (by simp))]
  change fderiv ℝ (fun y => p (q.1, meridian y)) q.2 a = _
  exact fderiv_meridian ((hp.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) _ _

/-- The first angular derivative has its actual centrifugal entries. -/
theorem meridian_angular_first {v : VelocityField} (hv : ContDiff ℝ ∞ v) {t : ℝ}
    (hrot : AxisymmetricVelocity v t) {x : CIVCirculation.Plane} (hx : x.1 ≠ 0) :
    fderiv ℝ (fun z => v (t, z)) (meridian x) (e 1) =
      pack (-component v 1 (t, x) / x.1) (component v 0 (t, x) / x.1) 0 := by
  have hh := fderiv_angular_eq hrot
    ((hv.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) (meridian x))
  have hA : angular (meridian x) = x.1 • e 1 := by
    ext i
    fin_cases i <;> simp [angular, meridian, pack, e_apply]
  rw [hA, map_smul] at hh
  ext i
  have hc := congrArg (fun z : Space => z i) hh
  fin_cases i
  · simp [PiLp.smul_apply, smul_eq_mul, angular, pack, e_apply, component, meridian] at hc ⊢
    exact (eq_div_iff hx).mpr (by linarith [hc])
  · simp [PiLp.smul_apply, smul_eq_mul, angular, pack, e_apply, component, meridian] at hc ⊢
    exact (eq_div_iff hx).mpr (by linarith [hc])
  · have hz : x.1 * (fderiv ℝ (fun z => v (t, z)) (meridian x) (e 1)) 2 = 0 := by
      simpa [PiLp.smul_apply, smul_eq_mul, angular] using hc
    have hz' := (mul_eq_zero.mp hz).resolve_left hx
    simpa [pack, e_apply] using hz'

private theorem component_first_radial {v : VelocityField} (hv : ContDiff ℝ ∞ v)
    (p : ProfilePoint) (i : Fin 3) :
    directional (spaceDirection 0) (component v i) p =
      (fderiv ℝ (fun z => v (p.1, z)) (meridian p.2) (e 0)) i := by
  simpa only [spaceDirection, ite_true, meridian, pack, one_smul, zero_smul, add_zero] using
    component_space_derivative hv p i (1, 0)

private theorem component_first_axial {v : VelocityField} (hv : ContDiff ℝ ∞ v)
    (p : ProfilePoint) (i : Fin 3) :
    directional (spaceDirection 1) (component v i) p =
      (fderiv ℝ (fun z => v (p.1, z)) (meridian p.2) (e 2)) i := by
  simpa only [spaceDirection, show (1 : Fin 2) ≠ 0 by decide, ite_false,
    meridian, pack, one_smul, zero_smul, zero_add] using component_space_derivative hv p i (0, 1)

private theorem component_second_radial {v : VelocityField} (hv : ContDiff ℝ ∞ v)
    (p : ProfilePoint) (i : Fin 3) :
    directional (spaceDirection 0) (directional (spaceDirection 0) (component v i)) p =
      (fderiv ℝ (fun y => fderiv ℝ (fun z => v (p.1, z)) y (e 0)) (meridian p.2) (e 0)) i := by
  simpa only [spaceDirection, ite_true, meridian, pack, one_smul, zero_smul, add_zero] using
    component_space_second hv p i (1, 0)

private theorem component_second_axial {v : VelocityField} (hv : ContDiff ℝ ∞ v)
    (p : ProfilePoint) (i : Fin 3) :
    directional (spaceDirection 1) (directional (spaceDirection 1) (component v i)) p =
      (fderiv ℝ (fun y => fderiv ℝ (fun z => v (p.1, z)) y (e 2)) (meridian p.2) (e 2)) i := by
  simpa only [spaceDirection, show (1 : Fin 2) ≠ 0 by decide, ite_false,
    meridian, pack, one_smul, zero_smul, zero_add] using component_space_second hv p i (0, 1)

/-- The angular Hessian of each meridional component is determined
by the same velocity and its first derivatives. -/
theorem meridian_angular_hessian {v : VelocityField} (hv : ContDiff ℝ ∞ v) {t : ℝ}
    (hrot : AxisymmetricVelocity v t) {x : CIVCirculation.Plane} (hx : x.1 ≠ 0) :
    (fderiv ℝ (fun y => fderiv ℝ (fun z => v (t, z)) y (e 1)) (meridian x) (e 1)) 0 =
      directional (spaceDirection 0) (component v 0) (t, x) / x.1 -
        component v 0 (t, x) / x.1 ^ 2 ∧
    (fderiv ℝ (fun y => fderiv ℝ (fun z => v (t, z)) y (e 1)) (meridian x) (e 1)) 2 =
      directional (spaceDirection 0) (component v 2) (t, x) / x.1 := by
  have hh := meridian_angular_second hv hrot x
  have h0 := congrArg (fun z : Space => z 0) hh
  have h2 := congrArg (fun z : Space => z 2) hh
  rw [meridian_angular_first hv hrot hx] at h0 h2
  simp [PiLp.smul_apply, smul_eq_mul, angular, pack, e_apply] at h0 h2
  rw [component_first_radial hv, component_first_radial hv]
  constructor
  · field_simp at h0 ⊢
    nlinarith [h0]
  · apply (eq_div_iff hx).mpr
    simpa only [mul_comm] using h2

private theorem advection_components {v : VelocityField} (hv : ContDiff ℝ ∞ v) {t : ℝ}
    (hrot : AxisymmetricVelocity v t) {x : CIVCirculation.Plane} (hx : x.1 ≠ 0) :
    advection v t (meridian x) 0 =
      component v 0 (t, x) * directional (spaceDirection 0) (component v 0) (t, x) +
      component v 2 (t, x) * directional (spaceDirection 1) (component v 0) (t, x) -
      component v 1 (t, x) ^ 2 / x.1 ∧
    advection v t (meridian x) 2 =
      component v 0 (t, x) * directional (spaceDirection 0) (component v 2) (t, x) +
      component v 2 (t, x) * directional (spaceDirection 1) (component v 2) (t, x) := by
  have hvec : v (t, meridian x) = component v 0 (t, x) • e 0 +
      component v 1 (t, x) • e 1 + component v 2 (t, x) • e 2 := by
    ext i
    fin_cases i <;> simp [component, meridian, e_apply]
  have he : advection v t (meridian x) =
      component v 0 (t, x) • fderiv ℝ (fun z => v (t, z)) (meridian x) (e 0) +
      component v 1 (t, x) • fderiv ℝ (fun z => v (t, z)) (meridian x) (e 1) +
      component v 2 (t, x) • fderiv ℝ (fun z => v (t, z)) (meridian x) (e 2) := by
    unfold advection spatialDerivative
    conv_lhs => rw [hvec]
    simp only [map_add, map_smul]
  rw [he, meridian_angular_first hv hrot hx]
  simp only [component_first_radial hv, component_first_axial hv,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pack, e_apply]
  constructor
  · simp
    ring
  · simp

private theorem laplacian_components {v : VelocityField} (hv : ContDiff ℝ ∞ v) {t : ℝ}
    (hrot : AxisymmetricVelocity v t) {x : CIVCirculation.Plane} (hx : x.1 ≠ 0) :
    spatialLaplacian v t (meridian x) 0 =
      directional (spaceDirection 0) (directional (spaceDirection 0) (component v 0)) (t, x) +
      directional (spaceDirection 0) (component v 0) (t, x) / x.1 -
      component v 0 (t, x) / x.1 ^ 2 +
      directional (spaceDirection 1) (directional (spaceDirection 1) (component v 0)) (t, x) ∧
    spatialLaplacian v t (meridian x) 2 =
      directional (spaceDirection 0) (directional (spaceDirection 0) (component v 2)) (t, x) +
      directional (spaceDirection 0) (component v 2) (t, x) / x.1 +
      directional (spaceDirection 1) (directional (spaceDirection 1) (component v 2)) (t, x) := by
  have ha := meridian_angular_hessian hv hrot hx
  simp only [spatialLaplacian, spatialDerivative, Fin.sum_univ_three, PiLp.add_apply,
    component_second_radial hv, component_second_axial hv, ha.1, ha.2]
  constructor
  · ring
  · trivial

def radialResidual (V S W P : Profile) : Profile := fun q =>
  directional (1, (0, 0)) V q + V q * directional (spaceDirection 0) V q +
    W q * directional (spaceDirection 1) V q - S q ^ 2 / q.2.1 -
      directional (spaceDirection 0) (directional (spaceDirection 0) V) q -
      directional (spaceDirection 0) V q / q.2.1 -
      directional (spaceDirection 1) (directional (spaceDirection 1) V) q +
      V q / q.2.1 ^ 2 + directional (spaceDirection 0) P q

def axialResidual (V W P : Profile) : Profile := fun q =>
  directional (1, (0, 0)) W q + V q * directional (spaceDirection 0) W q +
    W q * directional (spaceDirection 1) W q -
      directional (spaceDirection 0) (directional (spaceDirection 0) W) q -
      directional (spaceDirection 0) W q / q.2.1 -
      directional (spaceDirection 1) (directional (spaceDirection 1) W) q +
      directional (spaceDirection 1) P q

def meridianDivergence (V W : Profile) : Profile := fun q =>
  directional (spaceDirection 0) V q + V q / q.2.1 + directional (spaceDirection 1) W q

/-- Both raw scalar residuals are components of the actual Cartesian
momentum residual. No scalar PDE is an input. -/
theorem residuals_eq_actual {v : VelocityField} {p : PressureField}
    (hv : ContDiff ℝ ∞ v) (hp : ContDiff ℝ ∞ p) {t : ℝ}
    (hrot : AxisymmetricVelocity v t) {x : CIVCirculation.Plane} (hx : x.1 ≠ 0) :
    radialResidual (component v 0) (component v 1) (component v 2) (meridianPressure p) (t, x) =
      navierStokesResidual v p t (meridian x) 0 ∧
    axialResidual (component v 0) (component v 2) (meridianPressure p) (t, x) =
      navierStokesResidual v p t (meridian x) 2 := by
  have hA := advection_components hv hrot hx
  have hL := laplacian_components hv hrot hx
  have hPR : directional (spaceDirection 0) (meridianPressure p) (t, x) =
      fderiv ℝ (fun z => p (t, z)) (meridian x) (e 0) := by
    simpa only [spaceDirection, ite_true, meridian, pack, one_smul, zero_smul, add_zero] using
      meridianPressure_space hp (t, x) (1, 0)
  have hPZ : directional (spaceDirection 1) (meridianPressure p) (t, x) =
      fderiv ℝ (fun z => p (t, z)) (meridian x) (e 2) := by
    simpa only [spaceDirection, show (1 : Fin 2) ≠ 0 by decide, ite_false,
      meridian, pack, one_smul, zero_smul, zero_add] using meridianPressure_space hp (t, x) (0, 1)
  have hgrad (i : Fin 3) : pressureGradient p t (meridian x) i =
      fderiv ℝ (fun z => p (t, z)) (meridian x) (e i) := by
    fin_cases i <;> simp [pressureGradient, Fin.sum_univ_three, e_apply]
  unfold radialResidual axialResidual
  simp only [navierStokesResidual, PiLp.add_apply, PiLp.sub_apply, hgrad,
    hA.1, hA.2, hL.1, hL.2, hPR, hPZ, component_time hv]
  constructor <;> ring

/-- Actual physical incompressibility has the cylindrical curvature
term. It is not zero divergence for the four-dimensional radial lift. -/
theorem divergence_eq_actual {v : VelocityField} (hv : ContDiff ℝ ∞ v) {t : ℝ}
    (hrot : AxisymmetricVelocity v t) {x : CIVCirculation.Plane} (hx : x.1 ≠ 0) :
    meridianDivergence (component v 0) (component v 2) (t, x) =
      spatialDivergence v t (meridian x) := by
  simp only [meridianDivergence, component_first_radial hv, component_first_axial hv,
    spatialDivergence, spatialDerivative, Fin.sum_univ_three]
  rw [meridian_angular_first hv hrot hx]
  simp [pack, e_apply]

/-- A spatial momentum germ supplies the genuine scalar force values
on an off-axis meridian neighbourhood. -/
theorem residuals_eq_force_germ {v F : VelocityField} {p : PressureField}
    (hv : ContDiff ℝ ∞ v) (hp : ContDiff ℝ ∞ p) {t : ℝ}
    (hrot : AxisymmetricVelocity v t) {x : CIVCirculation.Plane} (hx : x.1 ≠ 0)
    (heq : (fun y => navierStokesResidual v p t y) =ᶠ[𝓝 (meridian x)] fun y => F (t, y)) :
    (fun y => radialResidual (component v 0) (component v 1) (component v 2)
      (meridianPressure p) (t, y)) =ᶠ[𝓝 x] (fun y => component F 0 (t, y)) ∧
    (fun y => axialResidual (component v 0) (component v 2)
      (meridianPressure p) (t, y)) =ᶠ[𝓝 x] (fun y => component F 2 (t, y)) := by
  have hforce := heq.comp_tendsto meridian_smooth.continuous.continuousAt.tendsto
  have haxis : ∀ᶠ y : CIVCirculation.Plane in 𝓝 x, y.1 ≠ 0 :=
    (continuous_fst.continuousAt.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hx))
  have hboth : ∀ᶠ y in 𝓝 x,
      radialResidual (component v 0) (component v 1) (component v 2) (meridianPressure p) (t, y) =
        component F 0 (t, y) ∧
      axialResidual (component v 0) (component v 2) (meridianPressure p) (t, y) =
        component F 2 (t, y) := by
    filter_upwards [hforce, haxis] with y hy hRy
    have hr := residuals_eq_actual hv hp hrot hRy
    exact ⟨hr.1.trans (congrArg (fun z : Space => z 0) hy),
      hr.2.trans (congrArg (fun z : Space => z 2) hy)⟩
  exact ⟨hboth.mono (fun _ h => h.1), hboth.mono (fun _ h => h.2)⟩

end Mettapedia.FluidDynamics.NavierStokes.CIVActualMeridianMomentum
