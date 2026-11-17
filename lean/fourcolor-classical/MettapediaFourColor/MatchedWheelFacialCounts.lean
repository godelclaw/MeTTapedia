import MettapediaFourColor.MatchedWheelFacialNormalization
import MettapediaFourColor.NativeFacialDegree

/-!
# Labelled facial counts for every actual matched-wheel quotient

Only designated free vertices can lose exterior incidences to digons.
Every other exterior degree is unchanged after faithful triangular
normalization. Counts retain actual dart occurrences, including parallel
edges. No empty-matching or six-valent-petal assumption is used.
-/
namespace FourColor.MatchedWheelFacialCounts

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Finite V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] [G.LocallyFinite]
  (rotation : Data G) (tri : Triangular rotation) (P : MatchedWheelOccurrence.Data G)

local notation "q" => CoreWheelRemote.quotient P
local notation "H" => QuotientDartGeometry.carrier rotation tri q
local notation "φ" => Hypermap.face (QuotientDartGeometry.original rotation)

omit [Finite V] [G.LocallyFinite] [DecidableEq V] [DecidableRel G.Adj] in
theorem outside_keep (v : V) (away : q v ≠ q P.hub) (x : G.Dart)
    (source : x.fst = v) : QuotientDartGeometry.keep q x := by
  intro same
  have equal : v = x.snd := CoreRemoteQuotient.singleton q P.hub
    (CoreWheelRemote.single_core P) away (by simpa only [source] using same)
  exact x.adj.ne (source.trans equal)

omit [Finite V] [G.LocallyFinite] [DecidableEq V] [DecidableRel G.Adj] in
include tri in
theorem second_target (x : G.Dart) : (φ (φ x)).snd = x.fst :=
  (QuotientDigonDeletion.original_face_source rotation (φ (φ x))).symm.trans
    (congrArg (fun e : G.Dart => e.fst)
      (QuotientDartGeometry.triangular rotation tri x))

omit [Finite V] [G.LocallyFinite] [DecidableEq V] [DecidableRel G.Adj] in
theorem middle_joined (x : {e : G.Dart // QuotientDartGeometry.keep q e})
    (away : q x.val.fst ≠ q P.hub) (two : (H).face ((H).face x) = x) :
    q (φ x.val).fst = q (φ x.val).snd := by
  by_contra different
  have first : QuotientDartGeometry.keep q (φ x.val) := different
  have second : QuotientDartGeometry.keep q (φ (φ x.val)) := by
    have kept := outside_keep P x.val.fst away
      (φ (φ x.val)).symm (second_target rotation tri x.val)
    exact kept.symm
  have triangle : (H).face ((H).face ((H).face x)) = x := by
    apply Subtype.ext
    change (TriangleFaceRestriction.next φ (QuotientDartGeometry.keep q)
      (TriangleFaceRestriction.next φ (QuotientDartGeometry.keep q)
        (TriangleFaceRestriction.next φ (QuotientDartGeometry.keep q) x))).val = x.val
    simp only [TriangleFaceRestriction.next,dite_eq_left first,dite_eq_left second,
      QuotientDartGeometry.triangular rotation tri,dite_eq_left x.property]
  rw [two] at triangle
  exact PairedDigonFaces.face_ne H (QuotientDartGeometry.plain rotation tri q)
    (QuotientDartGeometry.loopless rotation tri q) x triangle

omit [Finite V] [G.LocallyFinite] [DecidableEq V] [DecidableRel G.Adj] in
theorem free_of_petal (v : V) (away : q v ≠ q P.hub)
    (i : Fin (P.n + 2)) (edge : G.Adj (P.petal i) v) :
    v = P.free i := by
  have notCluster : v ∉ P.cluster := by
    intro member
    exact away ((JointWheelQuotient.quotient_eq_hub_iff
      (CoreWheelRemote.family P) (CoreWheelRemote.separated P) () v).mpr member)
  have notHub : v ≠ P.hub := by intro same; exact notCluster (same ▸ P.hub_mem_cluster)
  have notPetal : ∀ j, v ≠ P.petal j := by
    intro j same
    exact notCluster (same ▸ P.petal_mem_cluster j)
  rcases P.attachments i v edge notHub notPetal with hat | free
  · exact False.elim (notCluster (P.hat_mem_cluster hat))
  · exact free

omit [Finite V] [G.LocallyFinite] [DecidableEq V] [DecidableRel G.Adj] in
theorem outside_digon_free (x : {e : G.Dart // QuotientDartGeometry.keep q e})
    (away : q x.val.fst ≠ q P.hub) (two : (H).face ((H).face x) = x) :
    ∃ i, x.val.fst = P.free i := by
  have joined := middle_joined rotation tri P x away two
  have clusterFirst : q (φ x.val).fst = q P.hub := by
    rcases CoreWheelRemote.single_core P _ _ joined with equal | atCore
    · exact False.elim ((φ x.val).adj.ne equal)
    · exact atCore
  have clusterSecond : q (φ x.val).snd = q P.hub := joined.symm.trans clusterFirst
  have firstMember : (φ x.val).fst ∈ P.cluster :=
    (JointWheelQuotient.quotient_eq_hub_iff
      (CoreWheelRemote.family P) (CoreWheelRemote.separated P) () _).mp clusterFirst
  have secondMember : (φ x.val).snd ∈ P.cluster :=
    (JointWheelQuotient.quotient_eq_hub_iff
      (CoreWheelRemote.family P) (CoreWheelRemote.separated P) () _).mp clusterSecond
  have petal : (∃ i, (φ x.val).fst = P.petal i) ∨
      (∃ i, (φ x.val).snd = P.petal i) := by
    by_cases first : ∃ i, (φ x.val).fst = P.petal i
    · exact Or.inl first
    · apply Or.inr
      by_contra second
      exact P.rigid_independent firstMember secondMember
        (by simpa only [not_exists] using first) (by simpa only [not_exists] using second)
        (φ x.val).adj
  rcases petal with ⟨i,atFirst⟩ | ⟨i,atSecond⟩
  · have target : x.val.snd = P.petal i :=
      (QuotientDigonDeletion.original_face_source rotation x.val).symm.trans atFirst
    have edge : G.Adj (P.petal i) x.val.fst := by simpa only [target] using x.val.adj.symm
    exact ⟨i,free_of_petal P x.val.fst away i edge⟩
  · have edge : G.Adj (P.petal i) x.val.fst := by
      have raw := (φ (φ x.val)).adj
      simpa only [QuotientDigonDeletion.original_face_source,
        second_target rotation tri,atSecond] using raw
    exact ⟨i,free_of_petal P x.val.fst away i edge⟩

variable [Fintype V]

def star (v : V) : Finset {e : G.Dart // QuotientDartGeometry.keep q e} :=
  Finset.univ.filter (fun x => q x.val.fst = q v)

def digons (v : V) : Finset {e : G.Dart // QuotientDartGeometry.keep q e} :=
  Finset.univ.filter (fun x => (H).face ((H).face x) = x ∧ q x.val.fst = q v)

def triangles (v : V) : Finset {e : G.Dart // QuotientDartGeometry.keep q e} :=
  Finset.univ.filter (fun x => (H).face ((H).face ((H).face x)) = x ∧ q x.val.fst = q v)

omit [Finite V] [G.LocallyFinite] in
theorem no_free_digons (v : V) (away : q v ≠ q P.hub)
    (notFree : ∀ i, v ≠ P.free i) : digons rotation tri P v = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x member
  obtain ⟨two,label⟩ := (Finset.mem_filter.mp member).2
  have outside : q x.val.fst ≠ q P.hub := fun same => away (label.symm.trans same)
  obtain ⟨i,free⟩ := outside_digon_free rotation tri P x outside two
  have original := CoreRemoteQuotient.singleton q P.hub
    (CoreWheelRemote.single_core P) away label.symm
  exact notFree i (original.trans free)

omit [Finite V] [DecidableEq V] in
theorem star_count (v : V) (away : q v ≠ q P.hub) :
    (star P v).card = G.degree v := by
  have count : (star P v).card =
      (Finset.univ.filter fun x : G.Dart => x.fst = v).card := by
    apply Finset.card_bij (fun x _ => x.val)
    · intro x member
      have label := (Finset.mem_filter.mp member).2
      have source := (CoreRemoteQuotient.singleton q P.hub
        (CoreWheelRemote.single_core P) away label.symm).symm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,source⟩
    · intro x _ y _ same
      exact Subtype.ext same
    · intro x member
      have source := (Finset.mem_filter.mp member).2
      let y : {e : G.Dart // QuotientDartGeometry.keep q e} :=
        ⟨x,outside_keep P v away x source⟩
      exact ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,congrArg q source⟩,rfl⟩
  rw [G.dart_fst_fiber_card_eq_degree] at count
  exact count.trans (G.degree_instance_independent v _ _)

omit [Finite V] [G.LocallyFinite] in
theorem partition (v : V) :
    (triangles rotation tri P v).card +
      (digons rotation tri P v).card =
      (star P v).card := by
  let A := star P v
  let cubic (x : {e : G.Dart // QuotientDartGeometry.keep q e}) :=
    (H).face ((H).face ((H).face x)) = x
  have first : A.filter cubic = triangles rotation tri P v := by
    ext x
    simp only [A,star,triangles,Finset.mem_filter,Finset.mem_univ,true_and,cubic]
    exact and_comm
  have second : A.filter (fun x => ¬ cubic x) =
      digons rotation tri P v := by
    ext x
    have periods : ¬ cubic x ↔ (H).face ((H).face x) = x := by
      constructor
      · exact (CoreWheelNormalization.short_faces rotation tri q x).resolve_right
      · intro two three
        change (H).face ((H).face ((H).face x)) = x at three
        rw [two] at three
        exact PairedDigonFaces.face_ne H
          (QuotientDartGeometry.plain rotation tri q)
          (QuotientDartGeometry.loopless rotation tri q) x three
    simp only [A,star,digons,Finset.mem_filter,Finset.mem_univ,true_and,periods]
    exact and_comm
  have count := Finset.card_filter_add_card_filter_not (s := A) cubic
  rw [first,second] at count
  exact count

variable (N : MatchedWheelFacialNormalization.Form rotation tri P)
local instance : Finite N.Dart := N.finite
local instance : Fintype N.Dart := Fintype.ofFinite _
local instance : DecidableEq N.Dart := N.decEq

omit [Finite V] in
include tri in
theorem degree_balance (sphere : SphericalSixStarSupply.Sphere G rotation)
    (boundary : (G.induce (JointWheelExterior.boundary (CoreWheelRemote.family P) ())).Connected)
    (outer point : N.Dart) (v : V) (away : q v ≠ q P.hub)
    (atVertex : q (N.projection point).val.fst = q v) :
    EulerianSphere.degree (NativeTriangularRealization.rotation N.toForm outer)
      ((NativeTriangularRealization.rotation N.toForm outer).vertOf point) +
      (digons rotation tri P v).card = G.degree v := by
  have faithful := (JointWheelCarrierPlanar.planar_and_faithful rotation tri sphere
    (CoreWheelRemote.family P) (CoreWheelRemote.separated P)
    (MatchedWheelFacialNormalization.apart P) (fun _ => boundary)).2
  have actual := NativeFacialDegree.degree_count N faithful outer point
  rw [atVertex] at actual
  have count : Nat.card {x : {e : G.Dart // QuotientDartGeometry.keep q e} //
      (H).face ((H).face ((H).face x)) = x ∧ q x.val.fst = q v} =
      (triangles rotation tri P v).card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_of_subtype _ (fun x => by
      simp only [triangles,Finset.mem_filter,Finset.mem_univ,true_and])
  rw [count] at actual
  have total := partition rotation tri P v
  rw [← actual,star_count P v away] at total
  exact total

omit [Finite V] in
include tri in
theorem outside_exact (sphere : SphericalSixStarSupply.Sphere G rotation)
    (boundary : (G.induce (JointWheelExterior.boundary (CoreWheelRemote.family P) ())).Connected)
    (outer point : N.Dart) (v : V) (away : q v ≠ q P.hub)
    (atVertex : q (N.projection point).val.fst = q v) (notFree : ∀ i, v ≠ P.free i) :
    EulerianSphere.degree (NativeTriangularRealization.rotation N.toForm outer)
      ((NativeTriangularRealization.rotation N.toForm outer).vertOf point) = G.degree v := by
  have balance := degree_balance rotation tri P N sphere boundary outer point v away atVertex
  rw [no_free_digons rotation tri P v away notFree,Finset.card_empty,Nat.add_zero] at balance
  exact balance

end
end FourColor.MatchedWheelFacialCounts
