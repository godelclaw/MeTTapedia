import Mettapedia.GraphTheory.FourColor.RetainedShoreFaceReturn
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! # Exact degree and edge counts on complementary graph shores

Retained darts partition into internal and crossing incidences. Reversal
pairs the crossing incidences on opposite sides. The resulting degree
conservation counts actual induced edges and original darts.
-/

namespace Mettapedia.GraphTheory.FourColor.GraphShoreIncidenceCount

open _root_.SimpleGraph SimpleGraphDartRotation
open GoertzelV24RotationCutDartDecomposition
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] (data : Data G) (side : Set V)

local instance graphEdges : Fintype G.edgeSet := G.fintypeEdgeSet

/-- A finite forest extends inside the complete graph to a tree on the
same vertices. The empty carrier is included. -/
theorem acyclic_edges_le_vertices (acyclic : G.IsAcyclic) :
    Fintype.card G.edgeSet ≤ Fintype.card V := by
  cases isEmpty_or_nonempty V with
  | inl empty =>
    letI := empty
    simp
  | inr inhabited =>
    letI := inhabited
    obtain ⟨tree, contains, _below, isTree⟩ :=
      (SimpleGraph.connected_top (V := V)).exists_isTree_le_of_le_of_isAcyclic
        (show G ≤ ⊤ from le_top) acyclic
    letI : DecidableRel tree.Adj := Classical.decRel _
    letI : Fintype tree.edgeSet := tree.fintypeEdgeSet
    let map : G.edgeSet → tree.edgeSet := fun e => ⟨e.val, SimpleGraph.edgeSet_mono contains e.property⟩
    have injective : Function.Injective map := by
      intro e f equal
      exact Subtype.ext (congrArg (fun e : tree.edgeSet => e.val) equal)
    have lower := Fintype.card_le_of_injective map injective
    have count := isTree.card_edgeFinset
    rw [SimpleGraph.edgeFinset_card] at count
    omega

section Rotation

variable {E : Type} [Fintype E] [DecidableEq E]
    (RS : RotationSystem V E) (keep : V → Prop)

theorem retained_card_filter : Fintype.card (RetainedDart RS keep) =
    (Finset.univ.filter fun d : RS.D => keep (RS.vertOf d)).card := by
  calc
    _ = Fintype.card {d : RS.D // keep (RS.vertOf d)} :=
      Fintype.card_congr (Equiv.refl _)
    _ = _ := Fintype.card_subtype _

theorem retained_degree_sum : Fintype.card (RetainedDart RS keep) =
    ∑ v ∈ Finset.univ.filter keep, (RS.dartsAt v).card := by
  rw [retained_card_filter]
  rw [Finset.card_eq_sum_card_fiberwise (f := RS.vertOf)
    (t := Finset.univ.filter keep) (by
      intro d member
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp member).2⟩)]
  apply Finset.sum_congr rfl
  intro v member
  have inside := (Finset.mem_filter.mp member).2
  apply congrArg Finset.card
  ext d
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, RotationSystem.dartsAt]
  exact ⟨And.right, fun based => ⟨based.symm ▸ inside, based⟩⟩

theorem retained_complement_card :
    Fintype.card (RetainedDart RS keep) + Fintype.card (RetainedDart RS (fun v => ¬ keep v)) =
      Fintype.card RS.D := by
  let e : RetainedDart RS keep ⊕ RetainedDart RS (fun v => ¬ keep v) ≃ RS.D :=
    { toFun := Sum.elim (fun d => d.val) (fun d => d.val)
      invFun := fun d => if h : keep (RS.vertOf d) then .inl ⟨d, h⟩ else .inr ⟨d, h⟩
      left_inv := by
        intro d
        cases d with
        | inl d => simp [d.property]
        | inr d => simp [d.property]
      right_inv := by
        intro d
        by_cases h : keep (RS.vertOf d) <;> simp [h] }
  have count := Fintype.card_congr e
  rw [Fintype.card_sum] at count
  exact count

end Rotation

def oppositeBoundary : BoundaryDart data.toRotationSystem (· ∈ side) ≃
    BoundaryDart data.toRotationSystem (fun v => v ∉ side) where
  toFun b := ⟨⟨b.val.val.symm, b.property⟩, by
    change ¬¬ (b.val.val.fst ∈ side)
    exact not_not_intro b.val.property⟩
  invFun b := ⟨⟨b.val.val.symm, by
    change b.val.val.snd ∈ side
    exact not_not.mp b.property⟩, b.val.property⟩
  left_inv b := by
    apply Subtype.ext
    apply Subtype.ext
    exact SimpleGraph.Dart.symm_symm _
  right_inv b := by
    apply Subtype.ext
    apply Subtype.ext
    exact SimpleGraph.Dart.symm_symm _

theorem internal_card : Fintype.card (InternalDart data.toRotationSystem (· ∈ side)) =
    2 * Fintype.card (G.induce side).edgeSet := by
  let e := (RetainedShoreFaceReturn.internalEquiv data side).symm.trans
    (InducedShoreRotation.dartEquiv data side)
  rw [Fintype.card_congr e]
  simpa only [SimpleGraph.edgeFinset_card] using (G.induce side).dart_card_eq_twice_card_edges

/-- Crossing incidences cancel jointly across the two shores. -/
theorem degree_conservation :
    2 * Fintype.card (G.induce side).edgeSet +
        Fintype.card (RetainedDart data.toRotationSystem (fun v => v ∉ side)) =
      2 * Fintype.card (G.induce {v | v ∉ side}).edgeSet +
        Fintype.card (RetainedDart data.toRotationSystem (· ∈ side)) := by
  have first := Fintype.card_congr (retainedDartEquivInternalSumBoundary data.toRotationSystem (· ∈ side))
  have second := Fintype.card_congr
    (retainedDartEquivInternalSumBoundary data.toRotationSystem (fun v => v ∉ side))
  rw [Fintype.card_sum, internal_card data side] at first
  rw [Fintype.card_sum] at second
  have internalSecond : Fintype.card (InternalDart data.toRotationSystem (fun v => v ∉ side)) =
      2 * Fintype.card (G.induce {v | v ∉ side}).edgeSet :=
    (Fintype.card_congr (Equiv.refl _)).trans (internal_card data {v | v ∉ side})
  rw [internalSecond] at second
  have boundary := Fintype.card_congr (oppositeBoundary data side)
  omega

/-- The exact original edge boundary of an arbitrary vertex predicate. -/
def edgeBoundary : Finset G.edgeSet :=
  GoertzelV24RotationVertexCutProfile.vertexSetCrossingEdges data.toRotationSystem
    (Finset.univ.filter fun v => v ∈ side)

theorem mem_edgeBoundary (edge : G.edgeSet) :
    edge ∈ edgeBoundary data side ↔ EdgeCrossesVertexSide G (fun v => v ∈ side) edge := by
  simpa only [edgeBoundary, Finset.mem_filter, Finset.mem_univ, true_and] using
    GoertzelV24RotationVertexCutProfile.mem_simpleGraph_vertexSetCrossingEdges_iff
      data (Finset.univ.filter fun v => v ∈ side) edge

theorem edgeBoundary_card :
    (edgeBoundary data side).card = Fintype.card (BoundaryDart data.toRotationSystem (· ∈ side)) := by
  have count := GoertzelV24DeletedRegionBoundaryOrder.card_boundaryDart_deletedRegionKeep
    data.toRotationSystem (Finset.univ.filter fun v => v ∈ side)
  have kept : GoertzelV24DeletedRegionRotationSplice.deletedRegionKeep
      (Finset.univ.filter fun v => v ∈ side) = fun v => v ∉ side := by
    funext v
    apply propext
    simp [GoertzelV24DeletedRegionRotationSplice.deletedRegionKeep]
  rw [kept] at count
  have opposite := Fintype.card_congr (oppositeBoundary data side)
  exact count.symm.trans opposite.symm

end
end Mettapedia.GraphTheory.FourColor.GraphShoreIncidenceCount
