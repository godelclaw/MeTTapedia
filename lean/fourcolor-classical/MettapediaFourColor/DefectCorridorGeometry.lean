import MettapediaFourColor.MinimumCorridorSeparation
import MettapediaFourColor.DefectCoreGeometry

/-!
# Shortest corridors and localized encounters on degree-five/six spheres

The sphere supplies the minimum connecting region. Its unbranched paths
are ambient geodesics. Two different corridors with intersecting radius-r
neighbourhoods meet within tree distance 2r of a terminal or junction.

These are constraints on actual geometry. They do not assert a rectangular
collar chart, a colour extension over the crowded core, or universal repair.
-/
namespace FourColor.DefectCorridorGeometry
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open MinimumRegionCore MinimumRegionGeometry
noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] [G.LocallyFinite]

theorem supplied (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
    (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6) :
    ∃ R : DefectRegionGeometry.Supplied G,
      let J := marked R.region.graph (regionTerminals G (SixStarCounting.defects G) R.region)
      (core G (SixStarCounting.defects G) R.region).card ≤ 64 ∧
      (∀ (a b : ↥R.region.vertices) (p : R.region.graph.Walk a b),
        p.IsPath → a ≠ b → (∀ v ∈ p.support, v ≠ a → v ≠ b → v ∉ J) →
        p.length = G.dist a.val b.val) ∧
      (∀ (x y : ↥R.region.vertices) (hx : x ∉ J) (hy : y ∉ J),
        ¬(R.region.graph.induce ((J : Set ↥R.region.vertices)ᶜ)).Reachable ⟨x,hx⟩ ⟨y,hy⟩ →
        ∀ (w : V) (r : ℕ), G.dist x.val w ≤ r → G.dist w y.val ≤ r →
        (∃ z ∈ J, R.region.graph.dist x z ≤ 2*r) ∧
        (∃ z ∈ J, R.region.graph.dist y z ≤ 2*r)) := by
  obtain ⟨R,bound,_⟩ := DefectCoreGeometry.supplied G rotation sphere degrees
  have twelve := SphericalSixStarSupply.defects_twelve G rotation sphere degrees
  have two : 2 ≤ (SixStarCounting.defects G).card := by omega
  refine ⟨R,bound,?_,?_⟩
  · intro a b p path different unmarked
    exact MinimumCorridorGeometry.unmarked_path_isometric G _ R.region two
      p path different unmarked
  · intro x y hx hy apart w r nearX nearY
    exact MinimumCorridorSeparation.shared_collar_near G _ R.region two sphere.connected
      x y hx hy apart w r nearX nearY

end
end FourColor.DefectCorridorGeometry
