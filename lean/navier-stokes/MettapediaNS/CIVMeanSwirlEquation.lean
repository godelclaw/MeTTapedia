import MettapediaNS.CIVRawCirculationRescaling
import MettapediaNS.CIVCirculationComparison

/-!
# The actual scalar swirl equation from circulation

Substitution of circulation `Gamma = R S` gives the swirl equation
off the axis. Its radial drift is `V - 1/R`; its reaction coefficient
is `V/R + 1/R^2`. The force is the angular component of the same
Cartesian momentum equation, with no force derivative assumed.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVMeanSwirlEquation

open Set Filter Function MeasureTheory
open _root_.NavierStokes.ProblemStatement
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint)
open _root_.NavierStokes.AxisymmetricResidual (pack)
open SwirlBudget CIVCirculation CIVActualCirculation CIVRawCirculationRescaling
open CIVComponentRescaling CIVPartialDiffusion CIVMeridianProfiles
open scoped Topology ContDiff

/-- Unit radial viscosity, with the indicated axial diffusion. The
physical mean equation below uses `delta = 1`. -/
def swirlOperator (δ : ℝ) (V W S : Profile) (t : ℝ) (x : Plane) : ℝ :=
  operator δ (fun q => V q - 2 / q.2.1) W S t x +
    (V (t, x) / x.1 + 1 / x.1 ^ 2) * S (t, x)

private theorem directional_add {f g : Profile} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (p v : ProfilePoint) :
    directional v (fun q => f q + g q) p = directional v f p + directional v g p := by
  unfold directional
  rw [fderiv_fun_add (hf.differentiable (by simp) p) (hg.differentiable (by simp) p)]
  rfl

private theorem directional_const_mul {f : Profile} (hf : ContDiff ℝ ∞ f)
    (c : ℝ) (p v : ProfilePoint) :
    directional v (fun q => c * f q) p = c * directional v f p := by
  have hh := congrArg (fun A : ProfilePoint →L[ℝ] ℝ => A v)
    (((hf.differentiable (by simp) p).hasFDerivAt.const_mul c).fderiv)
  simpa [directional] using hh

private theorem directional_radius_mul {S : Profile} (hS : ContDiff ℝ ∞ S)
    (p v : ProfilePoint) :
    directional v (fun q : ProfilePoint => q.2.1 * S q) p =
      v.2.1 * S p + p.2.1 * directional v S p := by
  have hR := (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).fst
  have hh := congrArg (fun A : ProfilePoint →L[ℝ] ℝ => A v)
    (hR.mul (hS.differentiable (by simp) p).hasFDerivAt).fderiv
  convert! hh using 1
  simp [directional, add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  ring

private theorem second_radius_mul {S : Profile} (hS : ContDiff ℝ ∞ S)
    (p v : ProfilePoint) :
    directional v (directional v (fun q : ProfilePoint => q.2.1 * S q)) p =
      2 * v.2.1 * directional v S p + p.2.1 * directional v (directional v S) p := by
  have he : directional v (fun q : ProfilePoint => q.2.1 * S q) =
      fun q => v.2.1 * S q + q.2.1 * directional v S q :=
    funext (fun q => directional_radius_mul hS q v)
  have hD := directional_smooth hS v
  rw [he, directional_add (contDiff_const.mul hS) (contDiff_snd.fst.mul hD),
    directional_const_mul hS, directional_radius_mul hD]
  ring

/-- The true circulation operator divides into the swirl operator
with the same radial velocity and the correct positive geometric term. -/
theorem radius_mul_operator {S : Profile} (hS : ContDiff ℝ ∞ S)
    (δ : ℝ) (V W : Profile) (t : ℝ) (x : Plane) (hx : x.1 ≠ 0) :
    operator δ V W (fun q : ProfilePoint => q.2.1 * S q) t x =
      x.1 * swirlOperator δ V W S t x := by
  have hG : ContDiff ℝ ∞ (fun q : ProfilePoint => q.2.1 * S q) := contDiff_snd.fst.mul hS
  rw [operator_eq_directional hG]
  unfold swirlOperator
  rw [operator_eq_directional hS]
  rw [second_radius_mul hS, second_radius_mul hS]
  simp only [directional_radius_mul hS, spaceDirection, ite_true,
    show (1 : Fin 2) ≠ 0 by decide, ite_false,
    zero_mul, zero_add, one_mul]
  field_simp [hx]
  ring

/-- Genuine Cartesian momentum identifies the source. Pressure enters
only through its actual angular derivative at the observed point. -/
theorem actual_swirl_equation {v : VelocityField} {p : PressureField} {F : VelocityField}
    (hv : ContDiff ℝ ∞ v) {t : ℝ} (hrot : AxisymmetricVelocity v t)
    {x : Plane} (hpress : angularDerivative p t (meridian x) = 0) (hx : x.1 ≠ 0)
    (heq : navierStokesResidual v p t (meridian x) = F (t, meridian x)) :
    swirlOperator 1 (component v 0) (component v 2) (component v 1) t x =
      F (t, meridian x) 1 := by
  have hh := operator_actualCirculation_of_pressure_torque_zero hv hrot hpress hx heq
  have hΓ : actualCirculation v = fun q : ProfilePoint => q.2.1 * component v 1 q :=
    funext (actualCirculation_eq_component v)
  rw [hΓ, radius_mul_operator (component_smooth hv 1) 1 _ _ t x hx] at hh
  have hforce : torque F t (meridian x) = x.1 * F (t, meridian x) 1 := by
    simp [torque, meridian, pack, coordinateVector]
  rw [hforce] at hh
  exact mul_left_cancel₀ hx hh

/-- Matching physical history germs preserves the complete swirl
operator, including its time derivative and both spatial second derivatives. -/
theorem swirlOperator_congr {V W S E A B : Profile} {t : ℝ} {x : Plane}
    (hV : V =ᶠ[𝓝 (t, x)] E) (hW : W =ᶠ[𝓝 (t, x)] A)
    (hS : S =ᶠ[𝓝 (t, x)] B) (δ : ℝ) :
    swirlOperator δ V W S t x = swirlOperator δ E A B t x := by
  have ht : (fun s => S (s, x)) =ᶠ[𝓝 t] fun s => B (s, x) :=
    hS.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt.tendsto
  have hs : (fun y => S (t, y)) =ᶠ[𝓝 x] fun y => B (t, y) :=
    hS.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt.tendsto
  have hd (v : Plane) : (fun y => fderiv ℝ (fun z => S (t, z)) y v)
      =ᶠ[𝓝 x] (fun y => fderiv ℝ (fun z => B (t, z)) y v) := by
    filter_upwards [hs.fderiv (𝕜 := ℝ)] with y hy
    rw [hy]
  unfold swirlOperator operator
  dsimp only
  rw [ht.deriv_eq, hs.fderiv_eq, (hd (1, 0)).fderiv_eq, (hd (0, 1)).fderiv_eq,
    hV.eq_of_nhds, hW.eq_of_nhds, hS.eq_of_nhds]

end Mettapedia.FluidDynamics.NavierStokes.CIVMeanSwirlEquation
