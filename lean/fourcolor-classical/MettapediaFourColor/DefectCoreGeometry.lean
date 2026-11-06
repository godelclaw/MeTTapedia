import MettapediaFourColor.MinimumRegionGeometry
import MettapediaFourColor.DefectRegionGeometry

/-!
# A bounded exceptional core on every degree-five/six sphere

The minimum region supplied from the input sphere has a core of at most
64 actual vertices. Every extra edge of its induced graph has both endpoints
in the core. Outside it, region vertices have degree two and induce a forest.
This counts vertices of the region, not its ambient collar; it does not
assert colour extension over the core or a bound on physical corridor width.
-/
namespace FourColor.DefectCoreGeometry
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] [G.LocallyFinite]

/-- The sphere alone supplies the region and its exceptional core. -/
theorem supplied (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
    (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6) :
    ∃ R : DefectRegionGeometry.Supplied G,
      let K := MinimumRegionGeometry.core G (SixStarCounting.defects G) R.region
      K.card ≤ 64 ∧
      (∀ v : ↥R.region.vertices, G.degree v.val = 5 → v ∈ K) ∧
      (∀ v : ↥R.region.vertices, v ∉ K →
        (G.induce (R.region.vertices : Set V)).degree v = 2 ∧
        ∀ w : ↥R.region.vertices, G.Adj v.val w.val ↔ R.region.graph.Adj v w) ∧
      ((G.induce (R.region.vertices : Set V)).induce ((K : Set ↥R.region.vertices)ᶜ)).IsAcyclic := by
  obtain ⟨R⟩ := DefectRegionGeometry.supplied G rotation sphere degrees
  have twelve := SphericalSixStarSupply.defects_twelve G rotation sphere degrees
  have two : 2 ≤ (SixStarCounting.defects G).card := by omega
  have bound := MinimumRegionGeometry.core_card G (SixStarCounting.defects G) R.region two
  refine ⟨R,by omega,?_,?_,MinimumRegionGeometry.outside_acyclic G _ R.region two⟩
  · intro v five
    apply MinimumRegionGeometry.core_contains G _ R.region
    simp [MinimumRegionGeometry.regionTerminals,SixStarCounting.defects,five]
  · intro v outside
    constructor
    · convert MinimumRegionGeometry.outside_degree G _ R.region two v outside using 1
      unfold SimpleGraph.degree
      congr 1
      ext w
      simp
    · exact MinimumRegionGeometry.outside_edges G _ R.region two v outside

end
end FourColor.DefectCoreGeometry
