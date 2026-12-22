import MettapediaFourColor.SourceConnectedFibres
import MettapediaFourColor.QuotientRegionCounts
import Mettapedia.GraphTheory.FourColor.GraphShoreIncidenceCount
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Exact exterior and regional counts under a single-fibre quotient

The complete induced exterior survives as a graph isomorphism. Regional
degree incidence and deletion of one quotient vertex then account for all
edges. No planarity, reconstruction or colouring premise is used here.
-/
namespace FourColor.SourceQuotientCounts

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24RotationCutDartDecomposition

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {X V : Type}
  (G : SimpleGraph X) (q : X → V) (core : V)
  (onto : Function.Surjective q) (single : SourceConnectedFibres.SingleCore q core)

include single in
theorem exterior_single {u v : X} (away : q u ≠ core) (same : q u = q v) : u = v := by
  rcases single u v same with equal | atCore
  · exact equal
  · exact (away atCore).elim

def exterior : (G.induce {v | q v ≠ core}) ≃g
    ((G.map q).induce {v | v ≠ core}) where
  toEquiv := QuotientRegionCounts.outsideEquiv q core
    (fun away same => exterior_single q core single away same) onto
  map_rel_iff' := by
    intro u v
    exact SourceConnectedFibres.outside_adjacency G q core single u.property v.property

include onto single in
theorem exterior_edges [Finite X] [Finite V] :
    Nat.card (G.induce {v | q v ≠ core}).edgeSet =
    Nat.card ((G.map q).induce {v | v ≠ core}).edgeSet := by
  classical
  let : Fintype X := Fintype.ofFinite _
  let : Fintype V := Fintype.ofFinite _
  have equal := (exterior G q core onto single).card_edgeFinset_eq
  rw [SimpleGraph.edgeFinset_card,SimpleGraph.edgeFinset_card] at equal
  simpa only [Nat.card_eq_fintype_card] using equal

include onto single in
theorem vertices [Finite X] [Finite V] :
    Nat.card V + Nat.card {v // q v = core} = Nat.card X + 1 :=
  QuotientRegionCounts.vertex_count q core
    (fun away same => exterior_single q core single away same) onto

variable [Fintype X] [DecidableEq X] [DecidableRel G.Adj]

theorem region_degrees (rotation : Data G) (side : Set X) :
    Nat.card (G.induce side).edgeSet + Nat.card G.edgeSet =
      Nat.card (G.induce {v | v ∉ side}).edgeSet +
        Nat.card (RetainedDart rotation.toRotationSystem (· ∈ side)) := by
  have total := G.dart_card_eq_twice_card_edges
  rw [SimpleGraph.edgeFinset_card] at total
  have split := GraphShoreIncidenceCount.retained_complement_card
    rotation.toRotationSystem (fun v => v ∈ side)
  have sides := GraphShoreIncidenceCount.degree_conservation rotation side
  simp only [← Nat.card_eq_fintype_card] at total split sides
  change Nat.card (RetainedDart rotation.toRotationSystem (· ∈ side)) +
    Nat.card (RetainedDart rotation.toRotationSystem (fun v => v ∉ side)) =
      Nat.card rotation.toRotationSystem.D at split
  change 2*Nat.card (G.induce side).edgeSet +
    Nat.card (RetainedDart rotation.toRotationSystem (fun v => v ∉ side)) =
      2*Nat.card (G.induce {v | v ∉ side}).edgeSet +
        Nat.card (RetainedDart rotation.toRotationSystem (· ∈ side)) at sides
  have darts : Nat.card rotation.toRotationSystem.D = Nat.card G.Dart :=
    Nat.card_congr (Equiv.refl _)
  omega

omit [Fintype X] [DecidableEq X] in
theorem puncture_edges [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] (v : V) :
    Nat.card (H.induce {w | w ≠ v}).edgeSet + H.degree v = Nat.card H.edgeSet := by
  classical
  have count := H.card_edgeFinset_induce_compl_singleton v
  rw [H.card_edgeFinset_deleteIncidenceSet v,
    SimpleGraph.edgeFinset_card,SimpleGraph.edgeFinset_card] at count
  have bound := H.degree_le_card_edgeFinset (v := v)
  rw [SimpleGraph.edgeFinset_card] at bound
  have same : Nat.card (H.induce {w | w ≠ v}).edgeSet =
      Nat.card (H.induce {v}ᶜ).edgeSet := Nat.card_congr (Equiv.refl _)
  simp only [← Nat.card_eq_fintype_card] at count bound
  omega

end
end FourColor.SourceQuotientCounts
