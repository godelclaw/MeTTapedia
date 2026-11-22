import MettapediaFourColor.SingleClusterFacialNormalization

/-!
# One exterior neighbour gives native degree two

At an exterior vertex of a connected cluster quotient, a retained
triangle has at least one other exterior vertex. If the original vertex
has exactly one exterior neighbour, precisely its two incident triangles
survive facial normalization. This counts actual incidences, including
parallel edges, rather than degrees in a simplified adjacency graph.
-/
namespace FourColor.SingleOutsideNeighbourDegree

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalOverlap SingleClusterFacialNormalization

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] (rotation : Data G) (tri : Triangular rotation) (K : Set V)

local notation "φ" => Hypermap.face (QuotientDartGeometry.original rotation)
local notation "H" => carrier rotation tri K

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem triangle_iff (a : Dart (G := G) K) (outside : a.val.fst ∉ K) :
    (H).face ((H).face ((H).face a)) = a ↔
      (φ a.val).fst ∉ K ∨ (φ a.val).snd ∉ K := by
  have last : QuotientDartGeometry.keep (Q K) (φ (φ a.val)) :=
    (outside_keep K a.val.fst outside (φ (φ a.val)).symm
      (second_target rotation tri a.val)).symm
  have cube := QuotientDartGeometry.triangular rotation tri
  have first_iff : QuotientDartGeometry.keep (Q K) (φ a.val) ↔
      (φ a.val).fst ∉ K ∨ (φ a.val).snd ∉ K := by
    constructor
    · intro live
      by_contra neither
      push Not at neither
      exact live ((SingleClusterQuotient.quotient_inside K neither.1).trans
        (SingleClusterQuotient.quotient_inside K neither.2).symm)
    · intro either same
      rcases (SingleClusterQuotient.quotient_eq K).mp same with equal | both
      · exact (φ a.val).adj.ne equal
      · exact either.elim (fun h => h both.1) (fun h => h both.2)
  constructor
  · intro three
    apply first_iff.mp
    by_contra absent
    have two : (H).face ((H).face a) = a := by
      apply Subtype.ext
      change (TriangleFaceRestriction.next φ (QuotientDartGeometry.keep (Q K))
        (TriangleFaceRestriction.next φ (QuotientDartGeometry.keep (Q K)) a)).val = a.val
      simp only [TriangleFaceRestriction.next,dite_eq_right absent,dite_eq_left last,
        cube,dite_eq_left a.property]
    rw [two] at three
    exact PairedDigonFaces.face_ne _ (QuotientDartGeometry.plain rotation tri (Q K))
      (QuotientDartGeometry.loopless rotation tri (Q K)) a three
  · intro either
    have first := first_iff.mpr either
    apply Subtype.ext
    change (TriangleFaceRestriction.next φ (QuotientDartGeometry.keep (Q K))
      (TriangleFaceRestriction.next φ (QuotientDartGeometry.keep (Q K))
        (TriangleFaceRestriction.next φ (QuotientDartGeometry.keep (Q K)) a))).val = a.val
    simp only [TriangleFaceRestriction.next,dite_eq_left first,dite_eq_left last,
      cube,dite_eq_left a.property]

variable (v w : V) (outside : v ∉ K) (other : w ∉ K) (edge : G.Adj v w)
  (unique : ∀ x, G.Adj v x → x ∉ K → x = w)

def first : Dart (G := G) K :=
  ⟨⟨(v,w),edge⟩,outside_keep K v outside _ rfl⟩

def second : Dart (G := G) K :=
  ⟨φ (⟨(w,v),edge.symm⟩ : G.Dart),outside_keep K v outside _
    (QuotientDigonDeletion.original_face_source rotation _)⟩

include other unique in
theorem triangles_pair : triangles rotation tri K v =
    {first K v w outside edge,second rotation K v w outside edge} := by
  let a := first K v w outside edge
  let b := second rotation K v w outside edge
  have source_b : b.val.fst = v := QuotientDigonDeletion.original_face_source rotation _
  have third_b : (φ b.val).snd = w := second_target rotation tri
    (⟨(w,v),edge.symm⟩ : G.Dart)
  ext x
  simp only [triangles,Finset.mem_filter,Finset.mem_univ,true_and,
    Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨three,labelled⟩
    have live : Q K v ≠ none :=
      fun same => outside ((SingleClusterQuotient.quotient_none K v).mp same)
    have source : x.val.fst = v :=
      (SingleClusterQuotient.single K live labelled.symm).symm
    rcases (triangle_iff rotation tri K x (source ▸ outside)).mp three with left | right
    · have target : x.val.snd = w := unique x.val.snd (source ▸ x.val.adj)
        (by simpa only [QuotientDigonDeletion.original_face_source] using left)
      exact Or.inl (Subtype.ext (by apply SimpleGraph.Dart.ext; exact Prod.ext source target))
    · have returned : (φ (φ x.val)).snd = v := (second_target rotation tri x.val).trans source
      have start : (φ (φ x.val)).fst = w :=
        (QuotientDigonDeletion.original_face_source rotation (φ x.val)).trans
          (unique (φ x.val).snd (by
            have hit := (φ (φ x.val)).adj.symm
            simpa only [returned,QuotientDigonDeletion.original_face_source] using hit) right)
      have equal : φ (φ x.val) = (⟨(w,v),edge.symm⟩ : G.Dart) := by
        apply SimpleGraph.Dart.ext
        exact Prod.ext start returned
      right
      apply Subtype.ext
      exact (QuotientDartGeometry.triangular rotation tri x.val).symm.trans
        (congrArg φ equal)
  · rintro (rfl | rfl)
    · refine ⟨(triangle_iff rotation tri K a outside).mpr (Or.inl ?_),rfl⟩
      simpa only [QuotientDigonDeletion.original_face_source,a,first] using other
    · refine ⟨(triangle_iff rotation tri K b (source_b ▸ outside)).mpr (Or.inr ?_),
        congrArg (Q K) source_b⟩
      simpa only [third_b] using other

include tri outside other edge unique in
theorem triangle_count : (triangles rotation tri K v).card = 2 := by
  rw [triangles_pair rotation tri K v w outside other edge unique,Finset.card_pair]
  intro same
  have value := congrArg Subtype.val same
  exact QuotientDigonDeletion.original_face_ne_reverse rotation tri
    (⟨(w,v),edge.symm⟩ : G.Dart) value.symm

variable (sphere : SphericalSixStarSupply.Sphere G rotation)
  (N : Form rotation tri K)
local instance : Finite N.Dart := N.finite
local instance : Fintype N.Dart := Fintype.ofFinite _
local instance : DecidableEq N.Dart := N.decEq

include sphere outside other edge unique in
theorem degree_two (inside : (G.induce K).Connected) (exterior : (G.induce Kᶜ).Connected)
    (cross : ∃ x ∈ K, ∃ y ∉ K, G.Adj x y) (outer point : N.Dart)
    (observed : label K (N.projection point) = Q K v) :
    EulerianSphere.degree (NativeTriangularRealization.rotation N.toForm outer)
      ((NativeTriangularRealization.rotation N.toForm outer).vertOf point) = 2 := by
  have balance := degree_balance rotation tri sphere K N inside exterior cross outer point
    v outside observed
  have total := partition rotation tri K v
  rw [triangle_count rotation tri K v w outside other edge unique,star_count K v outside] at total
  omega

end
end FourColor.SingleOutsideNeighbourDegree
