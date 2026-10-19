import MettapediaNS.CIVPressureGauge

/-!
# A local unforced history with nonzero harmonic pressure

The spatially uniform velocity `t^2 e_z` solves unforced Navier--Stokes
with pressure `-2 t z + a(t)`, for an arbitrary time-only gauge `a`.
The pressure reconstructed from the velocity retains the harmonic term.
This is a local test: the nonzero uniform velocity has infinite kinetic
energy on the whole space, so it is not a finite-energy singularity example.
-/

set_option autoImplicit false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVHarmonicPressureExample

open _root_.NavierStokes.ProblemStatement
open _root_.NavierStokes.AxisymmetricFields (projection)
open CIVPressureGauge
open scoped Topology ContDiff

def acceleratingFlow : VelocityField := fun q => q.1 ^ 2 • coordinateVector 2

def harmonicPressure (a : ℝ → ℝ) : PressureField := fun q => -2 * q.1 * q.2 2 + a q.1

theorem acceleratingFlow_smooth : ContDiff ℝ ∞ acceleratingFlow := by
  unfold acceleratingFlow
  fun_prop

private theorem temporal (t : ℝ) (x : Space) :
    temporalDerivative acceleratingFlow t x = (2 * t) • coordinateVector 2 := by
  have hd : HasDerivAt (fun s : ℝ => s ^ 2 • coordinateVector 2)
      ((2 * t) • coordinateVector 2) t := by
    simpa using ((hasDerivAt_id t).pow 2).smul_const (coordinateVector 2)
  exact hd.deriv

private theorem gradient (a : ℝ → ℝ) (t : ℝ) (x : Space) :
    pressureGradient (harmonicPressure a) t x = (-2 * t) • coordinateVector 2 := by
  have hd : HasFDerivAt (fun y : Space => -2 * t * y 2 + a t)
      ((-2 * t) • projection 2) x :=
    ((projection 2).hasFDerivAt.const_mul (-2 * t)).add_const (a t)
  unfold pressureGradient harmonicPressure
  rw [hd.fderiv]
  simp [coordinateVector, projection]

/-- The gauge needs no continuity or differentiability in time. This
is an actual local unforced equation with viscosity one. -/
theorem acceleratingFlow_momentum (a : ℝ → ℝ) (t : ℝ) (x : Space) :
    navierStokesResidual acceleratingFlow (harmonicPressure a) t x = 0 := by
  have ha : advection acceleratingFlow t x = 0 := by
    simp [advection, spatialDerivative, acceleratingFlow]
  have hL : spatialLaplacian acceleratingFlow t x = 0 := by
    simp [spatialLaplacian, spatialDerivative, acceleratingFlow]
  unfold navierStokesResidual
  rw [temporal, ha, hL, gradient]
  simp

theorem acceleratingFlow_incompressible (t : ℝ) (x : Space) :
    spatialDivergence acceleratingFlow t x = 0 := by
  simp [spatialDivergence, spatialDerivative, acceleratingFlow]

/-- The real harmonic pressure is preserved by the same-velocity
construction, despite its zero spatial Laplacian. -/
theorem canonicalPressure_acceleratingFlow (t : ℝ) (x : Space) :
    canonicalPressure acceleratingFlow (t, x) = -2 * t * x 2 := by
  have hp : ContDiff ℝ ∞ (harmonicPressure (fun _ => 0)) := by
    unfold harmonicPressure
    fun_prop
  have hh := canonicalPressure_eq_sub (p := harmonicPressure (fun _ => 0))
    (r := ‖x‖ + 1) acceleratingFlow_smooth
    ((hp.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)).contDiffOn
    (fun y _ => acceleratingFlow_momentum (fun _ => 0) t y)
    (mem_ball_zero_iff.mpr (lt_add_one ‖x‖))
  simpa [harmonicPressure] using hh

end Mettapedia.FluidDynamics.NavierStokes.CIVHarmonicPressureExample
