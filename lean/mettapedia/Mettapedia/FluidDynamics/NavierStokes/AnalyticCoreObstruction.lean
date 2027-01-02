module

public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Exact local agreement and analytic rigidity

The spatial identity principle used in Constantin--Ignatova--Vicol,
*Regularity of asymptotically axisymmetric solutions to the 3D Navier--Stokes
equations with analytic forcing*, arXiv:2609.20803v2, Remark 2.6.

An analytic scalar observation on a connected region cannot vanish on a
nonempty open patch and remain nonzero elsewhere in that region. Applied to
the axial velocity, this excludes exact agreement with a profile having
those two properties. The analytic input is explicit: this file proves
neither spatial analyticity of Navier--Stokes solutions nor the paper's
anisotropic regularity theorem. Approximate agreement is not excluded.

The proof reuses Mathlib's analytic identity theorem.
-/

public section

namespace Mettapedia.FluidDynamics.NavierStokes.AnalyticCoreObstruction

open Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Exact vanishing on an open patch propagates through the connected region. -/
theorem zero_on_region_of_open_patch {f : E → F} {region patch : Set E}
    (hf : AnalyticOnNhd ℝ f region) (hregion : IsPreconnected region)
    (hpatch : IsOpen patch) (hne : patch.Nonempty) (hsub : patch ⊆ region)
    (hzero : EqOn f 0 patch) : EqOn f 0 region := by
  obtain ⟨x, hx⟩ := hne
  apply hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hregion (hsub hx)
  filter_upwards [hpatch.mem_nhds hx] with y hy
  exact hzero hy

/-- The two observed values already obstruct analyticity; no growth estimate
or singularity assumption is needed. -/
theorem not_analytic_of_open_zero_nonzero {f : E → F} {region patch : Set E}
    (hregion : IsPreconnected region) (hpatch : IsOpen patch)
    (hne : patch.Nonempty) (hsub : patch ⊆ region)
    (hzero : EqOn f 0 patch) {x : E} (hx : x ∈ region) (hvalue : f x ≠ 0) :
    ¬ AnalyticOnNhd ℝ f region := by
  intro hf
  exact hvalue (zero_on_region_of_open_patch hf hregion hpatch hne hsub hzero hx)

local notation "Space" => EuclideanSpace ℝ (Fin 3)

/-- A velocity with analytic axial component cannot exactly reproduce a
profile whose axial component is zero on an open patch and nonzero at
another point of the same connected region. The profile itself need not
be analytic, and no constraint is imposed outside the region. -/
theorem no_exact_axial_replica {u profile : Space → Space}
    {region patch : Set Space}
    (hu : AnalyticOnNhd ℝ (fun x => u x 2) region)
    (hregion : IsPreconnected region) (hpatch : IsOpen patch)
    (hne : patch.Nonempty) (hsub : patch ⊆ region)
    (hzero : ∀ x ∈ patch, profile x 2 = 0)
    {x : Space} (hx : x ∈ region) (hvalue : profile x 2 ≠ 0) :
    ¬ EqOn u profile region := by
  intro heq
  have hz : EqOn (fun y => u y 2) 0 patch := by
    intro y hy
    change u y 2 = 0
    rw [heq (hsub hy)]
    exact hzero y hy
  have hux := zero_on_region_of_open_patch hu hregion hpatch hne hsub hz hx
  exact hvalue ((congrArg (fun v : Space => v 2) (heq hx)).symm.trans hux)

end Mettapedia.FluidDynamics.NavierStokes.AnalyticCoreObstruction
