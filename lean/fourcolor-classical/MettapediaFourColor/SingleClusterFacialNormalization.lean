import MettapediaFourColor.SingleClusterCarrier
import MettapediaFourColor.CoreWheelNormalization
import MettapediaFourColor.NativeFacialDegree

/-!
# Exact native degree accounting for a connected cluster quotient

The actual planar retained-dart carrier supplies a terminating triangular
normal form with the same complete quotient graph. Each exterior star is
partitioned into its triangular and digonal incidences. The latter count
is exactly the loss of native degree after normalization. A digon at an
exterior vertex has both other vertices of its original triangle in the
cluster. No wheel shape or colouring premise is used in these counts.
-/
namespace FourColor.SingleClusterFacialNormalization

open SimpleGraph Equiv Equiv.Perm Hypermap
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] (rotation : Data G) (tri : Triangular rotation)
  (sphere : SphericalSixStarSupply.Sphere G rotation) (K : Set V)

abbrev Q := SingleClusterQuotient.quotient K
abbrev Source := SingleClusterQuotient.source K G
abbrev Dart := SingleClusterCarrier.Dart (G := G) K
abbrev carrier := SingleClusterCarrier.carrier rotation tri K
abbrev label (d : Dart (G := G) K) := Q K d.val.fst
abbrev Form := NativeFacialNormalization.Form (Source (G := G) K)
  (carrier rotation tri K) (label (G := G) K)

include sphere in
theorem connected (outside : (G.induce Kᶜ).Connected)
    (cross : ∃ v ∈ K, ∃ w ∉ K, G.Adj v w) : (carrier rotation tri K).Connected := by
  have onto := SingleClusterCarrier.label_surjective rotation sphere K cross
  have nonempty : Nonempty (Dart (G := G) K) := by
    obtain ⟨d,_⟩ := onto none
    exact ⟨d⟩
  have outside' : (G.induce {v | Q K v ≠ none}).Connected := by
    rw [SingleClusterCarrier.outside_eq]
    exact outside
  exact QuotientExteriorOrbits.connected rotation tri (Q K) none
    (fun h same => SingleClusterQuotient.single K h same) sphere.cyclic outside' nonempty

include sphere in
theorem supplied (inside : (G.induce K).Connected) (outside : (G.induce Kᶜ).Connected)
    (cross : ∃ v ∈ K, ∃ w ∉ K, G.Adj v w) :
    Nonempty ((Source (G := G) K).Coloring Color) ∨ Nonempty (Form rotation tri K) := by
  have geometry := SingleClusterCarrier.planar_and_faithful rotation tri sphere K
    inside outside cross
  exact NativeFacialNormalization.normalize (Source (G := G) K)
    (carrier rotation tri K) (label (G := G) K)
    (QuotientDartGeometry.label_node rotation tri (Q K))
    (SingleClusterCarrier.label_surjective rotation sphere K cross) geometry.2
    (QuotientDartGeometry.realizes_adjacency rotation tri (Q K))
    (QuotientDartGeometry.plain rotation tri (Q K))
    (QuotientDartGeometry.loopless rotation tri (Q K))
    (connected rotation tri sphere K outside cross) geometry.1
    (CoreWheelNormalization.short_faces rotation tri (Q K))

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem outside_keep (v : V) (away : v ∉ K) (x : G.Dart) (source : x.fst = v) :
    QuotientDartGeometry.keep (Q K) x := by
  intro same
  rcases (SingleClusterQuotient.quotient_eq K).mp same with equal | both
  · exact x.adj.ne equal
  · exact away (source ▸ both.1)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
include tri in
theorem second_target (x : G.Dart) :
    ((QuotientDartGeometry.original rotation).face
      ((QuotientDartGeometry.original rotation).face x)).snd = x.fst :=
  (QuotientDigonDeletion.original_face_source rotation
    ((QuotientDartGeometry.original rotation).face
      ((QuotientDartGeometry.original rotation).face x))).symm.trans
    (congrArg (fun e : G.Dart => e.fst) (QuotientDartGeometry.triangular rotation tri x))

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
include tri in
theorem digon_middle (x : Dart (G := G) K) (away : x.val.fst ∉ K)
    (two : (carrier rotation tri K).face ((carrier rotation tri K).face x) = x) :
    ((QuotientDartGeometry.original rotation).face x.val).fst ∈ K ∧
      ((QuotientDartGeometry.original rotation).face x.val).snd ∈ K := by
  let φ := (QuotientDartGeometry.original rotation).face
  have joined : Q K (φ x.val).fst = Q K (φ x.val).snd := by
    by_contra different
    have first : QuotientDartGeometry.keep (Q K) (φ x.val) := different
    have second : QuotientDartGeometry.keep (Q K) (φ (φ x.val)) := by
      have kept := outside_keep K x.val.fst away (φ (φ x.val)).symm
        (second_target rotation tri x.val)
      exact kept.symm
    have cube : ∀ d, φ (φ (φ d)) = d := QuotientDartGeometry.triangular rotation tri
    have three : (carrier rotation tri K).face
        ((carrier rotation tri K).face ((carrier rotation tri K).face x)) = x := by
      apply Subtype.ext
      change (TriangleFaceRestriction.next φ (QuotientDartGeometry.keep (Q K))
        (TriangleFaceRestriction.next φ (QuotientDartGeometry.keep (Q K))
          (TriangleFaceRestriction.next φ (QuotientDartGeometry.keep (Q K)) x))).val = x.val
      simp only [TriangleFaceRestriction.next,dite_eq_left first,dite_eq_left second,
        cube,dite_eq_left x.property]
    rw [two] at three
    exact PairedDigonFaces.face_ne _ (QuotientDartGeometry.plain rotation tri (Q K))
      (QuotientDartGeometry.loopless rotation tri (Q K)) x three
  rcases (SingleClusterQuotient.quotient_eq K).mp joined with equal | both
  · exact ((φ x.val).adj.ne equal).elim
  · exact both

def star (v : V) : Finset (Dart (G := G) K) := Finset.univ.filter (fun x => label K x = Q K v)
def digons (v : V) : Finset (Dart (G := G) K) := Finset.univ.filter
  (fun x => (carrier rotation tri K).face ((carrier rotation tri K).face x) = x ∧ label K x = Q K v)
def triangles (v : V) : Finset (Dart (G := G) K) := Finset.univ.filter
  (fun x => (carrier rotation tri K).face
    ((carrier rotation tri K).face ((carrier rotation tri K).face x)) = x ∧ label K x = Q K v)

theorem digons_positive {x y z : V}
    (corner : ExceptionalCoreOrientation.Corner rotation x z y)
    (first_inside : x ∈ K) (last_inside : z ∈ K) (outside : y ∉ K) :
    0 < (digons rotation tri K y).card := by
  let a : G.Dart := ⟨(x,y),corner.2.1⟩
  have same : Q K x = Q K z := (SingleClusterQuotient.quotient_inside K first_inside).trans
    (SingleClusterQuotient.quotient_inside K last_inside).symm
  have different : Q K x ≠ Q K y := by
    intro equal
    have atY : Q K y = none := equal.symm.trans
      (SingleClusterQuotient.quotient_inside K first_inside)
    exact outside ((SingleClusterQuotient.quotient_none K y).mp atY)
  have live : QuotientDartGeometry.keep (Q K) a := different
  obtain ⟨first,last⟩ := QuotientDigonDeletion.corner_supplier rotation tri (Q K)
    corner same different
  let root := QuotientDigonDeletion.liveDart (Q K) a live
  let b := (carrier rotation tri K).face root
  have two : (carrier rotation tri K).face ((carrier rotation tri K).face b) = b :=
    congrArg (carrier rotation tri K).face
      (QuotientDigonDeletion.face_returns rotation tri (Q K) a live first last)
  have source : b.val.fst = y := by
    have value := QuotientDigonDeletion.face_first rotation tri (Q K) a live first
    exact (congrArg (fun d : G.Dart => d.fst) value).trans
      (QuotientDigonDeletion.original_face_source rotation a)
  exact Finset.card_pos.mpr ⟨b,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,two,congrArg (Q K) source⟩⟩

theorem star_count (v : V) (away : v ∉ K) : (star (G := G) K v).card = G.degree v := by
  have live : Q K v ≠ none := fun same => away ((SingleClusterQuotient.quotient_none K v).mp same)
  have count : (star (G := G) K v).card =
      (Finset.univ.filter fun x : G.Dart => x.fst = v).card := by
    apply Finset.card_bij (fun x _ => x.val)
    · intro x member
      have observed := (Finset.mem_filter.mp member).2
      have source := (SingleClusterQuotient.single K live observed.symm).symm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,source⟩
    · intro x _ y _ same
      exact Subtype.ext same
    · intro x member
      have source := (Finset.mem_filter.mp member).2
      let y : Dart (G := G) K := ⟨x,outside_keep K v away x source⟩
      exact ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,congrArg (Q K) source⟩,rfl⟩
  rw [G.dart_fst_fiber_card_eq_degree] at count
  exact count.trans (G.degree_instance_independent v _ _)

theorem partition (v : V) : (triangles rotation tri K v).card +
    (digons rotation tri K v).card = (star (G := G) K v).card := by
  let A := star (G := G) K v
  let cubic (x : Dart (G := G) K) := (carrier rotation tri K).face
    ((carrier rotation tri K).face ((carrier rotation tri K).face x)) = x
  have first : A.filter cubic = triangles rotation tri K v := by
    ext x
    simp only [A,star,triangles,Finset.mem_filter,Finset.mem_univ,true_and,cubic]
    exact and_comm
  have second : A.filter (fun x => ¬ cubic x) = digons rotation tri K v := by
    ext x
    have periods : ¬ cubic x ↔
        (carrier rotation tri K).face ((carrier rotation tri K).face x) = x := by
      constructor
      · exact (CoreWheelNormalization.short_faces rotation tri (Q K) x).resolve_right
      · intro two three
        change (carrier rotation tri K).face
          ((carrier rotation tri K).face ((carrier rotation tri K).face x)) = x at three
        rw [two] at three
        exact PairedDigonFaces.face_ne _ (QuotientDartGeometry.plain rotation tri (Q K))
          (QuotientDartGeometry.loopless rotation tri (Q K)) x three
    simp only [A,star,digons,Finset.mem_filter,Finset.mem_univ,true_and,periods]
    exact and_comm
  have count := Finset.card_filter_add_card_filter_not (s := A) cubic
  rwa [first,second] at count

variable (N : Form rotation tri K)
local instance : Finite N.Dart := N.finite
local instance : Fintype N.Dart := Fintype.ofFinite _
local instance : DecidableEq N.Dart := N.decEq

include sphere in
theorem degree_balance (inside : (G.induce K).Connected) (outside : (G.induce Kᶜ).Connected)
    (cross : ∃ v ∈ K, ∃ w ∉ K, G.Adj v w) (outer point : N.Dart)
    (v : V) (away : v ∉ K) (observed : label K (N.projection point) = Q K v) :
    EulerianSphere.degree (NativeTriangularRealization.rotation N.toForm outer)
      ((NativeTriangularRealization.rotation N.toForm outer).vertOf point) +
      (digons rotation tri K v).card = G.degree v := by
  have faithful := (SingleClusterCarrier.planar_and_faithful rotation tri sphere K
    inside outside cross).2
  have actual := NativeFacialDegree.degree_count N faithful outer point
  rw [observed] at actual
  have count : Nat.card {x : Dart (G := G) K //
      (carrier rotation tri K).face ((carrier rotation tri K).face
        ((carrier rotation tri K).face x)) = x ∧ label K x = Q K v} =
      (triangles rotation tri K v).card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_of_subtype _ (fun x => by
      simp only [triangles,Finset.mem_filter,Finset.mem_univ,true_and])
  rw [count] at actual
  have total := partition rotation tri K v
  rw [← actual,star_count K v away] at total
  exact total

end
end FourColor.SingleClusterFacialNormalization
