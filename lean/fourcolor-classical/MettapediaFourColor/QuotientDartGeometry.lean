import MettapediaFourColor.TriangleFaceRestriction
import MettapediaFourColor.DualGraphQuery

/-!
# The retained-dart carrier of a labelled graph quotient

Retain precisely those darts whose endpoint labels differ. Their edge
pairing is unchanged; each triangular face uses its first return to these
darts. The resulting map is plain, loopless and has precubic dual. It has
strictly fewer darts whenever an actual edge is identified.

This is the map construction and its local geometry. Planarity and the
converse statement that one label has just one node orbit are not assumed
or claimed here.
-/

namespace FourColor.QuotientDartGeometry

open SimpleGraph
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap

noncomputable section

variable {V W : Type*} {G : SimpleGraph V} (rotation : Data G)
  (tri : Triangular rotation) (quotient : V → W)

abbrev original := (DualGraphQuery.map rotation).dual

def keep (d : G.Dart) : Prop := quotient d.fst ≠ quotient d.snd

theorem original_plain : (original rotation).Plain :=
  ⟨fun d => d.symm_symm, fun d => d.symm_ne⟩

theorem edge_closed (d : G.Dart) (kept : keep quotient d) :
    keep quotient ((original rotation).edge d) := kept.symm

include tri in
theorem triangular (d : G.Dart) : (original rotation).face
    ((original rotation).face ((original rotation).face d)) = d := tri d

abbrev carrier := TriangleFaceRestriction.map (keep quotient) (original rotation)
  (original_plain rotation) (edge_closed rotation quotient) (triangular rotation tri)

theorem plain : (carrier rotation tri quotient).Plain :=
  TriangleFaceRestriction.map_plain _ _ _ _ _

theorem dual_precubic : (carrier rotation tri quotient).dual.Precubic :=
  TriangleFaceRestriction.map_dual_precubic _ _ _ _ _

private theorem original_node_fst (d : G.Dart) :
    ((original rotation).node d).fst = d.fst := by
  change (rotation.vertexRotation.symm d).fst = d.fst
  have h := rotation.vertexRotation_fst (rotation.vertexRotation.symm d)
  simpa using h.symm

theorem label_node (d : {x : G.Dart // keep quotient x}) :
    quotient (((carrier rotation tri quotient).node d).val.fst) = quotient d.val.fst := by
  apply TriangleFaceRestriction.node_label _ _ _ _ _ (fun d : G.Dart => quotient d.fst)
  · intro d
    exact congrArg quotient (original_node_fst rotation d)
  · intro d removed
    exact (not_ne_iff.mp removed).symm

theorem loopless : (carrier rotation tri quotient).Loopless := by
  apply TriangleFaceRestriction.map_loopless _ _ _ _ _ (fun d : G.Dart => quotient d.fst)
  · intro d
    exact congrArg quotient (original_node_fst rotation d)
  · intro d removed
    exact (not_ne_iff.mp removed).symm
  · intro d kept
    exact kept

/-- The retained darts represent exactly the edges of the literal graph
quotient, in both directions. This does not identify its vertex orbits. -/
theorem realizes_adjacency (a b : W) : (G.map quotient).Adj a b ↔
    ∃ d : {x : G.Dart // keep quotient x},
      quotient d.val.fst = a ∧
        quotient (((carrier rotation tri quotient).edge d).val.fst) = b := by
  constructor
  · rintro ⟨different, u, v, edge, hu, hv⟩
    let d : G.Dart := ⟨(u, v), edge⟩
    have kept : keep quotient d := by
      change quotient u ≠ quotient v
      simpa only [hu, hv] using different
    exact ⟨⟨d, kept⟩, hu, hv⟩
  · rintro ⟨d, ha, hb⟩
    have unequal : quotient d.val.fst ≠ quotient d.val.snd := d.property
    have edge := SimpleGraph.map_adj_apply' d.val.adj unequal
    simpa only [ha, (show quotient d.val.snd = b from hb)] using edge

theorem strict_darts [Finite V] (d : G.Dart)
    (joined : quotient d.fst = quotient d.snd) :
    Nat.card {x : G.Dart // keep quotient x} < Nat.card G.Dart := by
  classical
  let : Fintype V := Fintype.ofFinite _
  let : Fintype G.Dart := Fintype.ofFinite _
  let : Fintype {x : G.Dart // keep quotient x} := Fintype.ofFinite _
  simpa only [Nat.card_eq_fintype_card] using
    Fintype.card_subtype_lt (x := d) (show ¬ keep quotient d from fun h => h joined)

end
end FourColor.QuotientDartGeometry
