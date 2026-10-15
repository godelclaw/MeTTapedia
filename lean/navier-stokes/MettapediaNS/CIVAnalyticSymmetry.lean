import MettapediaNS.AnalyticCoreObstruction
import MettapediaNS.AveragedSwirl
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Linear

/-!
# Analytic propagation of rotational symmetry

The fixed-time symmetry step of Constantin--Ignatova--Vicol,
arXiv:2609.20803v2, Section 2.2, using the actual rotation and angular mean
already defined in `AveragedSwirl`.

Analyticity is an explicit hypothesis, not a consequence of the NS equation
proved here. No quantitative lower bound on the open symmetry patch occurs
in the theorem. Approximate symmetry is not a hypothesis of this result.
-/

set_option autoImplicit false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVAnalyticSymmetry

open Set
open _root_.NavierStokes.ProblemStatement
open Mettapedia.FluidDynamics.NavierStokes.SwirlBudget
open Mettapedia.FluidDynamics.NavierStokes.AveragedSwirl
open Mettapedia.FluidDynamics.NavierStokes.AnalyticCoreObstruction

/-- A rotation-equivariant germ of an analytic vector field determines its
symmetry throughout the connected, rotation-invariant region. -/
theorem equivariant_of_open_patch {U : Space → Space} {region patch : Set Space}
    (hU : AnalyticOnNhd ℝ U region) (hregion : IsPreconnected region)
    (hrot : ∀ φ : ℝ, MapsTo (rot φ) region region)
    (hpatch : IsOpen patch) (hne : patch.Nonempty) (hsub : patch ⊆ region)
    (hcore : ∀ φ : ℝ, ∀ x ∈ patch, U (rot φ x) = rot φ (U x)) :
    ∀ φ : ℝ, ∀ x ∈ region, U (rot φ x) = rot φ (U x) := by
  intro φ
  have hleft : AnalyticOnNhd ℝ (fun x => U (rot φ x)) region :=
    hU.comp ((rotCLM φ).analyticOnNhd region) (hrot φ)
  have hright : AnalyticOnNhd ℝ (fun x => rot φ (U x)) region :=
    ((rotCLM φ).analyticOnNhd univ).comp hU (mapsTo_univ _ _)
  have hz : EqOn (fun x => U (rot φ x) - rot φ (U x)) 0 patch := by
    intro x hx
    exact sub_eq_zero.mpr (hcore φ x hx)
  intro x hx
  exact sub_eq_zero.mp
    (zero_on_region_of_open_patch (hleft.sub hright) hregion hpatch hne hsub hz hx)

/-- The existing normalized angular mean fixes an equivariant field. -/
theorem meanVel_eq_of_equivariant_at {U : Space → Space} {x : Space}
    (hU : ∀ φ : ℝ, U (rot φ x) = rot φ (U x)) : meanVel U x = U x := by
  have hrot : ∀ φ : ℝ, rot (-φ) (U (rot φ x)) = U x := by
    intro φ
    rw [hU φ, rot_rot, neg_add_cancel, rot_zero]
  simp only [meanVel, hrot, intervalIntegral.integral_const, sub_zero]
  rw [smul_smul, inv_mul_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0), one_smul]

/-- Exact symmetry on the open patch implies equality with the actual
angular average on the whole region. -/
theorem meanVel_eq_of_analytic_core {U : Space → Space} {region patch : Set Space}
    (hU : AnalyticOnNhd ℝ U region) (hregion : IsPreconnected region)
    (hrot : ∀ φ : ℝ, MapsTo (rot φ) region region)
    (hpatch : IsOpen patch) (hne : patch.Nonempty) (hsub : patch ⊆ region)
    (hcore : ∀ φ : ℝ, ∀ x ∈ patch, U (rot φ x) = rot φ (U x)) :
    EqOn (meanVel U) U region := by
  intro x hx
  apply meanVel_eq_of_equivariant_at
  intro φ
  exact equivariant_of_open_patch hU hregion hrot hpatch hne hsub hcore φ x hx

end Mettapedia.FluidDynamics.NavierStokes.CIVAnalyticSymmetry
