import MettapediaNS.CIVPrelimitPressure
import MettapediaNS.SwirlInflowBarrier

/-!
# Circulation of the actual Cartesian mean

The Cartesian swirl identity supplies the scalar equation directly.
Rotation invariance determines the missing angular derivatives on the
meridian. The resulting equation uses the actual circulation, velocity,
pressure and force; no global radial-energy profile is postulated.
The scalar operator is the one used by `CIVCirculationBarrier`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVActualCirculation

open Set Filter Function MeasureTheory
open _root_.NavierStokes.ProblemStatement
open _root_.NavierStokes.AxisymmetricResidual (pack)
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint)
open SwirlBudget CIVCirculation CIVComponentRescaling CIVMeridianProfiles
open scoped Topology ContDiff

/-- The generator of actual rotation invariance vanishes. -/
theorem invariant_scalar_generator {g : Space → ℝ} (hg : ContDiff ℝ ∞ g)
    (hrot : ∀ θ y, g (rot θ y) = g y) (y : Space) :
    y 0 * fderiv ℝ g y (e 1) - y 1 * fderiv ℝ g y (e 0) = 0 :=
  angularDerivative_eq_zero (p := fun q => g q.2) (t := 0) hrot
    (hg.differentiable (by simp) y)

/-- Differentiating the same generator identity gives the angular
second derivative on the meridian. -/
theorem invariant_scalar_second {g : Space → ℝ} (hg : ContDiff ℝ ∞ g)
    (hrot : ∀ θ y, g (rot θ y) = g y) {y : Space} (hy : y 1 = 0) :
    y 0 * fderiv ℝ (fun z => fderiv ℝ g z (e 1)) y (e 1) = fderiv ℝ g y (e 0) := by
  have hD := (contDiff_infty_iff_fderiv.mp hg).2
  have h0 : Differentiable ℝ (fun z => fderiv ℝ g z (e 0)) :=
    (hD.clm_apply contDiff_const).differentiable (by simp)
  have h1 : Differentiable ℝ (fun z => fderiv ℝ g z (e 1)) :=
    (hD.clm_apply contDiff_const).differentiable (by simp)
  let A : Space → ℝ := fun z => z 0 * fderiv ℝ g z (e 1) - z 1 * fderiv ℝ g z (e 0)
  have ha : A = fun _ => 0 := funext (invariant_scalar_generator hg hrot)
  have hd := (((hasFDerivAt_coord 0 y).mul (h1 y).hasFDerivAt).sub
    ((hasFDerivAt_coord 1 y).mul (h0 y).hasFDerivAt)).fderiv
  change fderiv ℝ (fun z => z 0 * fderiv ℝ g z (e 1) -
    z 1 * fderiv ℝ g z (e 0)) y = _ at hd
  have he : fderiv ℝ A y (e 1) = 0 := by rw [ha]; simp
  change fderiv ℝ (fun z => z 0 * fderiv ℝ g z (e 1) -
    z 1 * fderiv ℝ g z (e 0)) y (e 1) = 0 at he
  rw [hd] at he
  simp [e, coordinateVector, hy] at he
  simpa only [e, coordinateVector] using sub_eq_zero.mp he

/-- The first angular derivative vanishes at a nonzero meridian radius. -/
theorem invariant_scalar_first {g : Space → ℝ} (hg : ContDiff ℝ ∞ g)
    (hrot : ∀ θ y, g (rot θ y) = g y) {y : Space} (hy : y 1 = 0) (hr : y 0 ≠ 0) :
    fderiv ℝ g y (e 1) = 0 := by
  have hh := invariant_scalar_generator hg hrot y
  rw [hy, zero_mul, sub_zero] at hh
  exact (mul_eq_zero.mp hh).resolve_left hr

/-- The raw signed-radius meridian, without a square-root coordinate. -/
def meridian (x : Plane) : Space := pack x.1 0 x.2

private def meridianLinear : Plane →L[ℝ] Space :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (e 0) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (e 2)

private theorem meridianLinear_apply (x : Plane) : meridianLinear x = meridian x := by
  ext i
  fin_cases i <;> simp [meridianLinear, meridian, pack, e_apply]

theorem meridian_smooth : ContDiff ℝ ∞ meridian := by
  have he : meridian = meridianLinear := funext fun x => (meridianLinear_apply x).symm
  rw [he]
  exact meridianLinear.contDiff

theorem fderiv_meridian {g : Space → ℝ} (hg : Differentiable ℝ g) (x v : Plane) :
    fderiv ℝ (fun z => g (meridian z)) x v = fderiv ℝ g (meridian x) (meridian v) := by
  have hh := ((hg (meridian x)).hasFDerivAt.comp x
    (meridianLinear.hasFDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall fun z => (meridianLinear_apply z).symm))).fderiv
  have he := congrArg (fun L : Plane →L[ℝ] ℝ => L v) hh
  simpa only [ContinuousLinearMap.comp_apply, meridianLinear_apply, Function.comp_def] using he

theorem second_meridian {g : Space → ℝ} (hg : ContDiff ℝ ∞ g) (x v : Plane) :
    fderiv ℝ (fun y => fderiv ℝ (fun z => g (meridian z)) y v) x v =
      fderiv ℝ (fun y => fderiv ℝ g y (meridian v)) (meridian x) (meridian v) := by
  have he : (fun y => fderiv ℝ (fun z => g (meridian z)) y v) =
      fun y => fderiv ℝ g (meridian y) (meridian v) :=
    funext fun y => fderiv_meridian (hg.differentiable (by simp)) y v
  rw [he]
  exact fderiv_meridian (((contDiff_infty_iff_fderiv.mp hg).2.clm_apply
    contDiff_const).differentiable (by simp)) x v

/-- The actual Cartesian angular momentum restricted to a meridian. -/
def actualCirculation (v : VelocityField) : Profile := fun p =>
  swirlSlice (fun y => v (p.1, y)) (meridian p.2)

theorem actualCirculation_eq_component (v : VelocityField) (p : ProfilePoint) :
    actualCirculation v p = p.2.1 * component v 1 p := by
  simp [actualCirculation, swirlSlice, meridian, component, pack, coordinateVector]

theorem actualCirculation_smooth {v : VelocityField} (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (actualCirculation v) := by
  have he : actualCirculation v = fun p : ProfilePoint => p.2.1 * component v 1 p :=
    funext (actualCirculation_eq_component v)
  rw [he]
  exact contDiff_snd.fst.mul (component_smooth hv 1)

theorem actualCirculation_axis (v : VelocityField) (t z : ℝ) :
    actualCirculation v (t, (0, z)) = 0 := by
  simp [actualCirculation_eq_component]

/-- The actual circulation is a rotation-invariant scalar when the
velocity is equivariant. -/
theorem swirlSlice_invariant {v : VelocityField} {t : ℝ} (hrot : AxisymmetricVelocity v t)
    (θ : ℝ) (y : Space) :
    swirlSlice (fun z => v (t, z)) (rot θ y) = swirlSlice (fun z => v (t, z)) y := by
  have hh := CirculationFlux.swirl_rot θ y (v (t, rot θ y))
  rw [hrot θ y, AveragedSwirl.rot_rot, neg_add_cancel, rot_zero] at hh
  simpa only [swirlSlice, hrot θ y] using hh.symm

theorem swirlSlice_smooth {v : VelocityField} (hv : ContDiff ℝ ∞ v) (t : ℝ) :
    ContDiff ℝ ∞ (swirlSlice (fun y => v (t, y))) := by
  have hs : ContDiff ℝ ∞ (fun y : Space => v (t, y)) :=
    hv.comp (contDiff_const.prodMk contDiff_id)
  have h0 : ContDiff ℝ ∞ (fun y : Space => y 0) :=
    (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ ∞ (fun y : Space => y 1) :=
    (EuclideanSpace.proj (1 : Fin 3) : Space →L[ℝ] ℝ).contDiff
  exact (h0.mul (h1.comp hs)).sub (h1.mul (h0.comp hs))

/-- Cartesian momentum gives the actual raw meridian circulation
equation off the axis. The only forcing is the torque of that equation. -/
theorem operator_actualCirculation_of_pressure_torque_zero {v : VelocityField} {p : PressureField} {F : VelocityField}
    (hv : ContDiff ℝ ∞ v) {t : ℝ} (hrot : AxisymmetricVelocity v t)
    {x : Plane} (hpress : angularDerivative p t (meridian x) = 0) (hx : x.1 ≠ 0)
    (heq : navierStokesResidual v p t (meridian x) = F (t, meridian x)) :
    operator 1 (component v 0) (component v 2) (actualCirculation v) t x =
      torque F t (meridian x) := by
  let y := meridian x
  let g : Space → ℝ := swirlSlice (fun z => v (t, z))
  have hg : ContDiff ℝ ∞ g := swirlSlice_smooth hv t
  have hsym : ∀ θ z, g (rot θ z) = g z := swirlSlice_invariant hrot
  have hy : y 1 = 0 := by simp [y, meridian, pack, coordinateVector]
  have hy0 : y 0 = x.1 := by simp [y, meridian, pack, coordinateVector]
  have hfirst : fderiv ℝ g y (e 1) = 0 :=
    invariant_scalar_first hg hsym hy (by simpa only [hy0] using hx)
  have hsecond : fderiv ℝ (fun z => fderiv ℝ g z (e 1)) y (e 1) =
      fderiv ℝ g y (e 0) / x.1 := by
    apply (eq_div_iff hx).mpr
    have hh := invariant_scalar_second hg hsym hy
    rw [hy0] at hh
    linarith
  have homega : axialVorticity v t y = fderiv ℝ g y (e 0) / x.1 := by
    have hh := SwirlInflowBarrier.radial_swirl hrot
      ((hv.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) y)
    change y 0 * fderiv ℝ g y (e 0) + y 1 * fderiv ℝ g y (e 1) =
      SwirlInflowBarrier.horizSq y * axialVorticity v t y at hh
    simp only [SwirlInflowBarrier.horizSq, hy, hy0, mul_zero, add_zero] at hh
    apply (eq_div_iff hx).mpr
    apply mul_left_cancel₀ hx
    nlinarith
  have hvec : v (t, y) = v (t, y) 0 • e 0 + v (t, y) 1 • e 1 + v (t, y) 2 • e 2 := by
    ext i
    fin_cases i <;> simp [e_apply]
  have hadv : fderiv ℝ g y (v (t, y)) =
      v (t, y) 0 * fderiv ℝ g y (e 0) + v (t, y) 2 * fderiv ℝ g y (e 2) := by
    conv_lhs => rw [hvec]
    simp only [map_add, map_smul, smul_eq_mul, hfirst, mul_zero, add_zero]
  have hres : NavierStokesR3.ProblemStatement.navierStokesResidual 1 v p t y = F (t, y) := by
    simpa only [NavierStokesR3.ProblemStatement.navierStokesResidual, navierStokesResidual,
      one_smul] using heq
  have hsw := swirl_identity
    ((hv.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)).contDiffAt
    ((hv.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) t) hres
  rw [hpress, sub_zero, one_mul] at hsw
  change deriv (fun s => actualCirculation v (s, x)) t + fderiv ℝ g y (v (t, y)) =
    (∑ i : Fin 3, fderiv ℝ (fun z => fderiv ℝ g z (e i)) y (e i)) -
      2 * axialVorticity v t y + torque F t y at hsw
  rw [hadv, homega, Fin.sum_univ_three, hsecond] at hsw
  have hm0 : meridian (1, 0) = e 0 := by
    ext i
    fin_cases i <;> simp [meridian, pack, e_apply]
  have hm2 : meridian (0, 1) = e 2 := by
    ext i
    fin_cases i <;> simp [meridian, pack, e_apply]
  have hR : fderiv ℝ (fun z => actualCirculation v (t, z)) x (1, 0) = fderiv ℝ g y (e 0) := by
    simpa only [hm0, actualCirculation, g, y] using fderiv_meridian (hg.differentiable (by simp)) x (1, 0)
  have hZ : fderiv ℝ (fun z => actualCirculation v (t, z)) x (0, 1) = fderiv ℝ g y (e 2) := by
    simpa only [hm2, actualCirculation, g, y] using fderiv_meridian (hg.differentiable (by simp)) x (0, 1)
  have hRR : fderiv ℝ (fun z => fderiv ℝ (fun a => actualCirculation v (t, a)) z (1, 0)) x (1, 0) =
      fderiv ℝ (fun z => fderiv ℝ g z (e 0)) y (e 0) := by
    simpa only [hm0, actualCirculation, g, y] using second_meridian hg x (1, 0)
  have hZZ : fderiv ℝ (fun z => fderiv ℝ (fun a => actualCirculation v (t, a)) z (0, 1)) x (0, 1) =
      fderiv ℝ (fun z => fderiv ℝ g z (e 2)) y (e 2) := by
    simpa only [hm2, actualCirculation, g, y] using second_meridian hg x (0, 1)
  unfold operator
  rw [hR, hZ, hRR, hZZ]
  change deriv (fun s => actualCirculation v (s, x)) t +
    (v (t, y) 0 + 1 / x.1) * fderiv ℝ g y (e 0) +
    v (t, y) 2 * fderiv ℝ g y (e 2) -
    fderiv ℝ (fun z => fderiv ℝ g z (e 0)) y (e 0) -
    1 ^ 2 * fderiv ℝ (fun z => fderiv ℝ g z (e 2)) y (e 2) = torque F t y
  linear_combination hsw

/-- Axisymmetric pressure supplies the vanishing torque in the same
actual circulation equation. -/
theorem operator_actualCirculation {v : VelocityField} {p : PressureField} {F : VelocityField}
    (hv : ContDiff ℝ ∞ v) {t : ℝ} (hrot : AxisymmetricVelocity v t)
    (hpr : AxisymmetricPressure p t) (hp : Differentiable ℝ (fun y => p (t, y)))
    {x : Plane} (hx : x.1 ≠ 0)
    (heq : navierStokesResidual v p t (meridian x) = F (t, meridian x)) :
    operator 1 (component v 0) (component v 2) (actualCirculation v) t x =
      torque F t (meridian x) :=
  operator_actualCirculation_of_pressure_torque_zero hv hrot
    (angularDerivative_eq_zero hpr (hp (meridian x))) hx heq

end Mettapedia.FluidDynamics.NavierStokes.CIVActualCirculation
