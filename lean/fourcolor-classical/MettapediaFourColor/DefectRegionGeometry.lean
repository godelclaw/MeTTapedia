import MettapediaFourColor.DefectTreeSupply
import MettapediaFourColor.MinimalTerminalRegion

/-!
# A supplied defect region with actual separator and distance constraints

Euler provides the twelve terminals. Minimum connected-region geometry
then makes each retained degree-six vertex separate two degree-five
vertices, and bounds every replaceable connector by ambient distance.
The tree has at most ten junctions. No corridor-width or extension
hypothesis is inferred from these constraints.
-/
namespace FourColor.DefectRegionGeometry
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] [G.LocallyFinite]

structure Supplied where
  region : TerminalTreeSupply.Supplied G (SixStarCounting.defects G)
  junctions : (TerminalTreeSupply.branches region.graph).card ≤ 10
  exterior : ∀ v, v ∉ region.vertices → G.degree v = 6
  essential : ∀ v ∈ region.vertices, G.degree v = 6 →
    ∃ a b : ↥(region.vertices.erase v), G.degree a.val = 5 ∧ G.degree b.val = 5 ∧
      ¬(G.induce ((region.vertices.erase v : Finset V) : Set V)).Reachable a b
  shortcut : ∀ A B : Finset V,
    SixStarCounting.defects G ⊆ A ∪ B → A ∪ B ⊆ region.vertices →
    (G.induce (A : Set V)).Connected → (G.induce (B : Set V)).Connected →
    ∀ a ∈ A, ∀ b ∈ B, a ≠ b →
      (region.vertices \ (A ∪ B)).card + 1 ≤ G.dist a b

/-- The input is the spherical graph and its degree condition, not a
selected region or a successful colouring. -/
theorem supplied (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
    (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6) : Nonempty (Supplied G) := by
  obtain ⟨T,branches,outside,_⟩ := DefectTreeSupply.supplied G rotation sphere degrees
  have eligible : TerminalTreeSupply.Eligible G (SixStarCounting.defects G) T.vertices :=
    ⟨T.contains,Connected.mono T.included T.tree.connected⟩
  have twelve := SphericalSixStarSupply.defects_twelve G rotation sphere degrees
  have nonempty : (SixStarCounting.defects G).Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨⟨T,branches,outside,?_,?_⟩⟩
  · intro v hv six
    obtain ⟨a,b,ha,hb,apart⟩ := MinimalTerminalRegion.separates_terminals
      G (SixStarCounting.defects G) T.vertices eligible T.minimal nonempty v hv
      (by simp [SixStarCounting.defects,six])
    have afive : G.degree a.val = 5 := by
      have notSix : G.degree a.val ≠ 6 := (Finset.mem_filter.mp ha).2
      exact (degrees a.val).resolve_right notSix
    have bfive : G.degree b.val = 5 := by
      have notSix : G.degree b.val ≠ 6 := (Finset.mem_filter.mp hb).2
      exact (degrees b.val).resolve_right notSix
    exact ⟨a,b,afive,bfive,apart⟩
  · intro A B kept contained left right a ha b hb different
    exact MinimalTerminalRegion.connector_distance_bound G
      (SixStarCounting.defects G) T.vertices T.minimal sphere.connected
      A B kept contained left right a b ha hb different

end
end FourColor.DefectRegionGeometry
