import Mettapedia.GraphTheory.FourColor.GoertzelV24FourEdgeCutBoundaryToggle

/-! # Minimum small cyclic cuts in cubic graphs have distinct endpoints

The existing vertex-toggle realization preserves both cycle witnesses.
Two cut edges at one cubic vertex make its new boundary strictly smaller,
independently of whether the original small cut has three or four edges.
Minimum cardinality therefore supplies the matching property on both
actual shores, without a noncolourability assumption.
-/

namespace Mettapedia.GraphTheory.FourColor.CyclicMinimumMatching

open _root_.SimpleGraph GoertzelV24DeletedEdgeTrail
open GoertzelV24FourEdgeCutBoundaryToggle

noncomputable section
set_option autoImplicit false

variable {V : Type*} [Fintype V] [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

/-- Two incident cut edges at a cubic vertex strictly decrease the exact
boundary when that vertex changes sides. -/
theorem toggle_strict
    (cubic : ∀ v, (incidentEdgeFinset G v).card = 3)
    (cut : SmallCyclicEdgeCut G) (v : V) {e f : G.edgeSet}
    (different : e ≠ f) (incidentE : e ∈ incidentEdgeFinset G v)
    (incidentF : f ∈ incidentEdgeFinset G v)
    (inE : e ∈ cut.edgeCut) (inF : f ∈ cut.edgeCut) :
    (vertexSideBoundaryToggleEdges cut v).card < cut.edgeCut.card := by
  classical
  let incident := incidentEdgeFinset G v
  have pair : ({e, f} : Finset G.edgeSet) ⊆ cut.edgeCut ∩ incident := by
    intro x member
    simp only [Finset.mem_insert, Finset.mem_singleton] at member
    rcases member with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨inE, incidentE⟩
    · exact Finset.mem_inter.mpr ⟨inF, incidentF⟩
  have two : 2 ≤ (cut.edgeCut ∩ incident).card := by
    have h := Finset.card_le_card pair
    simpa only [Finset.card_pair different] using h
  have left := Finset.card_sdiff_add_card_inter cut.edgeCut incident
  have right := Finset.card_sdiff_add_card_inter incident cut.edgeCut
  have same : (incident ∩ cut.edgeCut).card = (cut.edgeCut ∩ incident).card := by
    rw [Finset.inter_comm]
  have disjoint : Disjoint (cut.edgeCut \ incident) (incident \ cut.edgeCut) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1
  have sum : (vertexSideBoundaryToggleEdges cut v).card =
      (cut.edgeCut \ incident).card + (incident \ cut.edgeCut).card :=
    Finset.card_union_of_disjoint disjoint
  have degree : incident.card = 3 := cubic v
  omega

private theorem no_shared_on_side
    (cubic : ∀ v, (incidentEdgeFinset G v).card = 3)
    (cut : SmallCyclicEdgeCut G)
    (minimum : ∀ other : SmallCyclicEdgeCut G, cut.edgeCut.card ≤ other.edgeCut.card)
    (v : V) (side : cut.side v) {e f : G.edgeSet}
    (different : e ≠ f) (incidentE : e ∈ incidentEdgeFinset G v)
    (incidentF : f ∈ incidentEdgeFinset G v)
    (inE : e ∈ cut.edgeCut) (inF : f ∈ cut.edgeCut) : False := by
  have strict := toggle_strict cubic cut v different incidentE incidentF inE inF
  let realized := removeSideVertexRealization cubic cut v side different
    incidentE incidentF inE inF
  have small : (vertexSideBoundaryToggleEdges cut v).card ≤ 4 :=
    le_trans (Nat.le_of_lt strict) cut.card_le_four
  let smaller := realized.toSmallCyclicEdgeCut small
  have lower := minimum smaller
  change cut.edgeCut.card ≤ (vertexSideBoundaryToggleEdges cut v).card at lower
  omega

/-- Any two edges of a minimum actual small cyclic cut incident with the
same original vertex are equal. Both shores use the same literal cut. -/
theorem endpoint_unique
    (cubic : ∀ v, (incidentEdgeFinset G v).card = 3)
    (cut : SmallCyclicEdgeCut G)
    (minimum : ∀ other : SmallCyclicEdgeCut G, cut.edgeCut.card ≤ other.edgeCut.card)
    (v : V) {e f : G.edgeSet}
    (inE : e ∈ cut.edgeCut) (inF : f ∈ cut.edgeCut)
    (incidentE : e ∈ incidentEdgeFinset G v)
    (incidentF : f ∈ incidentEdgeFinset G v) : e = f := by
  classical
  by_contra different
  by_cases side : cut.side v
  · exact no_shared_on_side cubic cut minimum v side different incidentE incidentF inE inF
  · exact no_shared_on_side cubic cut.compl minimum v side different incidentE incidentF inE inF

end
end Mettapedia.GraphTheory.FourColor.CyclicMinimumMatching
