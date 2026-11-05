import MettapediaFourColor.TerminalTreeSupply
import MettapediaFourColor.SphericalSixStarSupply

/-!
# Twelve spherical defects admit a tree with ten junctions

Euler supplies exactly twelve degree-five vertices. A minimal connected
region spanning them supplies an ambient tree with at most ten vertices
of tree degree at least three. Every ambient vertex outside the region
has degree six. This is a geometric bound on the number of junctions;
it makes no claim about strip width, separation, or colour extension.
-/
namespace FourColor.DefectTreeSupply
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] [G.LocallyFinite]

/-- All defects lie on one supplied tree; its edges are original graph
edges, and the number of branching vertices is independent of map size. -/
theorem supplied (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
    (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6) :
    ∃ T : TerminalTreeSupply.Supplied G (SixStarCounting.defects G),
      (TerminalTreeSupply.branches T.graph).card ≤ 10 ∧
      (∀ v : V, v ∉ T.vertices → G.degree v = 6) ∧
      (∀ v : V, G.degree v = 5 → v ∈ T.vertices) := by
  have twelve := SphericalSixStarSupply.defects_twelve G rotation sphere degrees
  obtain ⟨T⟩ := TerminalTreeSupply.supplied G sphere.connected (SixStarCounting.defects G)
  have bound := T.branches_le (SixStarCounting.defects G) (by omega)
  refine ⟨T,by omega,?_,?_⟩
  · intro v outside
    by_contra odd
    exact outside (T.contains (by simp [SixStarCounting.defects,odd]))
  · intro v five
    exact T.contains (by simp [SixStarCounting.defects,five])

end
end FourColor.DefectTreeSupply
