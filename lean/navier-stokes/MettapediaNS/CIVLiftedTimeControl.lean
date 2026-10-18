import MettapediaNS.CIVLiftedWeakEquation
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Local time control before the anisotropic limit

Spatial observations of the actual smooth lifted potential vorticity are
differentiated and estimated with all terms of the equation retained.
These are compactness inputs for CIV, arXiv:2609.20803v2, Section 4.
They are not original-data bounds for arbitrary Navier--Stokes histories.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVLiftedTimeControl

open MeasureTheory Set Function Filter
open CIVPartialDiffusion CIVPotentialLift CIVPotentialRescaling CIVLiftedWeakEquation
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint)
open scoped Topology ContDiff

section Observations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] in
/-- A compact spatial observation has the genuine time derivative obtained
by differentiating its smooth field. Compactness is used only to justify
this interchange; the subsequent PDE estimate does not bound `q_t`. -/
theorem hasDerivAt_observation {q : ℝ × E → ℝ} {ψ : E → ℝ}
    (hq : ContDiff ℝ ∞ q) (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (t : ℝ) :
    HasDerivAt (fun a => ∫ y, ψ y * q (a, y) ∂μ)
      (∫ y, ψ y * directional (1, 0) q (t, y) ∂μ) t := by
  let qt := directional (1, (0 : E)) q
  have hqt : Continuous qt := (directional_smooth hq (1, 0)).continuous
  have hderiv (a : ℝ) (y : E) : HasDerivAt (fun b => q (b, y)) (qt (a, y)) a := by
    exact ((hq.differentiable (by simp) (a, y)).hasFDerivAt).comp_hasDerivAt a
      ((hasDerivAt_id a).prodMk (hasDerivAt_const a y))
  have hbound := (isCompact_Icc.prod hc.isCompact).exists_bound_of_continuousOn
    (hqt.continuousOn : ContinuousOn qt (Icc (t - 1) (t + 1) ×ˢ tsupport ψ))
  obtain ⟨C, hC⟩ := hbound
  let bound : E → ℝ := fun y => ‖ψ y‖ * C
  have hbi : Integrable bound μ :=
    (hψ.integrable_of_hasCompactSupport hc).norm.mul_const C
  have hpoint : ∀ y a, a ∈ Icc (t - 1) (t + 1) →
      ‖ψ y * qt (a, y)‖ ≤ bound y := by
    intro y a ha
    by_cases hy : y ∈ tsupport ψ
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hC (a, y) ⟨ha, hy⟩) (norm_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hy, bound]
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (Icc_mem_nhds (by linarith : t - 1 < t) (by linarith : t < t + 1))
    (Eventually.of_forall fun a =>
      (hψ.mul (hq.continuous.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
    ((hψ.mul (hq.continuous.comp (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
      hc.mul_right)
    ((hψ.mul (hqt.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
    (Eventually.of_forall hpoint) hbi
    (Eventually.of_forall fun y a _ => (hderiv a y).const_mul (ψ y))
  exact h.2

end Observations

end Mettapedia.FluidDynamics.NavierStokes.CIVLiftedTimeControl
