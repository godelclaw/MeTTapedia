import MettapediaFourColor.HexFanCapacityGeometry

/-!
# Hexagonal fans cannot cancel every defect of the forty-two-vertex sphere

There are twelve pentagonal defects. Every hexagonal fan can contribute to
at most one of them. Independent hexagonal centres occupy the twenty central
triangles at most once each, and every centre occupies two triangles. Thus
cancellation requires at least twelve holes while geometry permits at most
ten. The argument quantifies over every family and every root choice.

Pentagonal holes and non-fan polygon fillings are outside this obstruction.
-/
namespace FourColor.HexFanCapacityObstruction
open Mettapedia.GraphTheory.FourColor EulerianSphere FanHoleSite FanHoleBatch
open GoertzelV24FaceDualConnectedness HexFanCapacityGeometry
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {I : Type*} (sites : I → Site R)
  (hex : ∀ i, (sites i).hexagon = true)

include hex

theorem hub_degree (i : I) : (star (sites i).hub).length = 6 := by
  rw [← native_degree]
  have arity := (sites i).arity
  simpa [hex i,FanHoleStencil.size,Site.hub] using arity

theorem defects_retained (v : V) (member : v ∈ defects) : v ∈ Kept sites := by
  intro i same
  have five := (Finset.mem_filter.mp member).2
  have six := hub_degree sites hex i
  rw [same] at five
  omega

theorem capacity (i : I) : ∑ v ∈ defects, (sites i).contribution v ≤ 1 := by
  have limit := one_defect_per_fan (sites i).dart (hub_degree sites hex i)
  simpa only [Site.contribution,hex i,FanHoleStencil.size] using limit

variable [Fintype I]

theorem at_least_twelve (cancel : Cancel sites) : 12 ≤ Fintype.card I := by
  have bound := FanRepairCapacity.native_demand R sites defects
    (fun v member => by rw [native_degree,(Finset.mem_filter.mp member).2])
    (defects_retained sites hex) (capacity sites hex) cancel
  rwa [twelve] at bound

theorem at_most_ten (independent : Independent R sites) : Fintype.card I ≤ 10 := by
  have bound := FanRepairCapacity.clique_packing (rotationPrimalGraph R)
    (fun i => (sites i).hub) blocks 2 independent
    (fun b x hx y hy different => by
      rw [primal]
      exact blocks_clique b x hx y hy different)
    (fun i => twice (sites i).hub (hub_degree sites hex i))
  norm_num only [Fintype.card_fin] at bound
  omega

/-- No independent hexagonal-fan programme closes the native parity equation,
even when its size, positions, pairings and all root choices are unrestricted. -/
theorem no_hexagonal_cancellation (independent : Independent R sites) : ¬Cancel sites := by
  intro cancel
  have lower := at_least_twelve sites hex cancel
  have upper := at_most_ten sites hex independent
  omega

end
end FourColor.HexFanCapacityObstruction
