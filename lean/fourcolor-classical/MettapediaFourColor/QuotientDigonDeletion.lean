import MettapediaFourColor.PairedDartDeletion
import MettapediaFourColor.QuotientDartGeometry
import MettapediaFourColor.WheelNeighborhood

/-!
# Suppressing the literal digon of one collapsed triangle edge

When one edge of an actual triangular face is internal to a quotient
fibre, its two other darts form an exact digon in the retained carrier.
Deleting one redundant paired edge is planar, loses two actual darts and
retains exactly the same quotient adjacency. The surviving vertices and
their full colouring constraints are unchanged. Iterated triangular
normalization is a further obligation.
-/
namespace FourColor.QuotientDigonDeletion

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V W : Type*} [finiteV : Finite V] [DecidableEq V]
  {G : SimpleGraph V} [G.LocallyFinite]
  (rotation : Data G) (tri : ExceptionalOverlap.Triangular rotation) (q : V → W)

local notation "F" => Hypermap.face (QuotientDartGeometry.original rotation)
local notation "H" => QuotientDartGeometry.carrier rotation tri q

omit [Finite V] [DecidableEq V] [G.LocallyFinite] in
theorem original_face_source (d : G.Dart) : (F d).fst = d.snd :=
  rotation.vertexRotation_fst d.symm

omit [Finite V] [DecidableEq V] [G.LocallyFinite] in
include tri in
theorem original_face_ne_reverse (a : G.Dart) : F a ≠ a.symm := by
  intro same
  have cube := QuotientDartGeometry.triangular rotation tri a
  have source : (F (F a)).fst = a.fst := by
    rw [original_face_source,same]
    rfl
  have target : (F (F a)).snd = a.fst :=
    (original_face_source rotation (F (F a))).symm.trans (congrArg (fun d => d.fst) cube)
  exact (F (F a)).adj.ne (source.trans target.symm)

omit [Finite V] [DecidableEq V] in
include tri in
theorem corner_supplier {x y z : V} (corner : ExceptionalCoreOrientation.Corner rotation x z y)
    (same : q x = q z) (different : q x ≠ q y) :
    let a : G.Dart := ⟨(x,y),corner.2.1⟩
    QuotientDartGeometry.keep q (F a) ∧ ¬ QuotientDartGeometry.keep q (F (F a)) := by
  let a : G.Dart := ⟨(x,y),corner.2.1⟩
  have rotated := ExceptionalCoreOrientation.Corner.rotate rotation tri
    (ExceptionalCoreOrientation.Corner.rotate rotation tri corner)
  have end_point : (F a).snd = z := congrArg (fun d : G.Dart => d.snd) rotated.2.2
  have first_source : (F a).fst = y := original_face_source rotation a
  have second_source : (F (F a)).fst = z :=
    (original_face_source rotation (F a)).trans end_point
  have cube := QuotientDartGeometry.triangular rotation tri a
  have second_target : (F (F a)).snd = x :=
    (original_face_source rotation (F (F a))).symm.trans (congrArg (fun d => d.fst) cube)
  constructor
  · change q (F a).fst ≠ q (F a).snd
    rw [first_source,end_point,← same]
    exact different.symm
  · intro kept
    apply kept
    rw [second_source,second_target]
    exact same.symm

variable (a : G.Dart) (live : QuotientDartGeometry.keep q a)
  (first : QuotientDartGeometry.keep q ((QuotientDartGeometry.original rotation).face a))
  (last : ¬ QuotientDartGeometry.keep q ((QuotientDartGeometry.original rotation).face
    ((QuotientDartGeometry.original rotation).face a)))

def liveDart : {d : G.Dart // QuotientDartGeometry.keep q d} := ⟨a,live⟩

omit [Finite V] [DecidableEq V] [G.LocallyFinite] in
include first in
theorem face_first : ((H).face (liveDart q a live)).val = F a := by
  change (TriangleFaceRestriction.next F (QuotientDartGeometry.keep q) ⟨a,live⟩).val = _
  simp only [TriangleFaceRestriction.next,dite_eq_left first]

omit [Finite V] [DecidableEq V] [G.LocallyFinite] in
include first last in
theorem face_returns : (H).face ((H).face (liveDart q a live)) = liveDart q a live := by
  apply Subtype.ext
  change (TriangleFaceRestriction.next F (QuotientDartGeometry.keep q)
    (TriangleFaceRestriction.next F (QuotientDartGeometry.keep q) ⟨a,live⟩)).val = a
  have cube := QuotientDartGeometry.triangular rotation tri a
  simp only [TriangleFaceRestriction.next,dite_eq_left first,dite_eq_right last,
    cube,dite_eq_left live]

omit [Finite V] [DecidableEq V] [G.LocallyFinite] in
include first in
theorem face_distinct : (H).face (liveDart q a live) ≠ liveDart q a live := by
  intro same
  have eq : F a = a := (face_first rotation tri q a live first).symm.trans
    (congrArg Subtype.val same)
  have sources := congrArg (fun d : G.Dart => d.fst) eq
  rw [original_face_source] at sources
  exact a.adj.ne sources.symm

omit [Finite V] [DecidableEq V] [G.LocallyFinite] in
include first in
theorem face_other_edge : (H).face (liveDart q a live) ≠ (H).edge (liveDart q a live) := by
  intro same
  apply original_face_ne_reverse rotation tri a
  exact (face_first rotation tri q a live first).symm.trans (congrArg Subtype.val same)

abbrev target := PairedDartDeletion.reduced H (QuotientDartGeometry.plain rotation tri q)
  (liveDart q a live)

abbrev value := PairedDartDeletion.value H (QuotientDartGeometry.plain rotation tri q)
  (liveDart q a live)

def label (d : {d : G.Dart // QuotientDartGeometry.keep q d}) : W := q d.val.fst

include finiteV first last in
theorem suppress (planar : (H).Planar) :
    (target rotation tri q a live).Planar ∧ (target rotation tri q a live).Plain ∧
    Nat.card (PairedDartDeletion.Dart H (QuotientDartGeometry.plain rotation tri q)
      (liveDart q a live)) + 2 = Nat.card {d : G.Dart // QuotientDartGeometry.keep q d} ∧
    (∀ u v, (G.map q).Adj u v ↔
      ∃ d : PairedDartDeletion.Dart H (QuotientDartGeometry.plain rotation tri q)
        (liveDart q a live),
        label q (value rotation tri q a live d) = u ∧
        label q (value rotation tri q a live ((target rotation tri q a live).edge d)) = v) := by
  let : Fintype V := Fintype.ofFinite V
  let plain := QuotientDartGeometry.plain rotation tri q
  have constant : ∀ d, label q ((H).node d) = label q d :=
    QuotientDartGeometry.label_node rotation tri q
  obtain ⟨b,bfirst,bsecond,source,endpoint⟩ := PairedDartDeletion.digon_replacement H plain
    (liveDart q a live) (label q) constant (face_returns rotation tri q a live first last)
      (face_distinct rotation tri q a live first) (face_other_edge rotation tri q a live first)
  refine ⟨PairedDartDeletion.planar H plain (liveDart q a live) planar,
    PairedDartDeletion.plain_reduced H plain (liveDart q a live),
    PairedDartDeletion.dart_count H plain (liveDart q a live),?_⟩
  exact PairedDartDeletion.realizes H plain (liveDart q a live) (label q) b bfirst bsecond
    source endpoint (G.map q) (QuotientDartGeometry.realizes_adjacency rotation tri q)

include finiteV first last in
theorem reconstruct
    (onto : Function.Surjective (label (G := G) q))
    (faithful : ∀ x y, label q x = label q y → (H).CNode x y)
    (k : PairedDartDeletion.Dart H (QuotientDartGeometry.plain rotation tri q)
      (liveDart q a live) → Color)
    (proper : (target rotation tri q a live).GraphColoring k) :
    ∃ C : (G.map q).Coloring Color,
      ∀ d, C (label q (value rotation tri q a live d)) = k d := by
  let : Fintype V := Fintype.ofFinite V
  let plain := QuotientDartGeometry.plain rotation tri q
  have constant : ∀ d, label q ((H).node d) = label q d :=
    QuotientDartGeometry.label_node rotation tri q
  obtain ⟨b,bfirst,bsecond,source,endpoint⟩ := PairedDartDeletion.digon_replacement H plain
    (liveDart q a live) (label q) constant (face_returns rotation tri q a live first last)
      (face_distinct rotation tri q a live first) (face_other_edge rotation tri q a live first)
  exact PairedDartDeletion.reconstruct_colouring H plain (liveDart q a live) (label q)
    b bfirst bsecond source endpoint (G.map q)
    (QuotientDartGeometry.realizes_adjacency rotation tri q) onto faithful k proper

end
end FourColor.QuotientDigonDeletion
