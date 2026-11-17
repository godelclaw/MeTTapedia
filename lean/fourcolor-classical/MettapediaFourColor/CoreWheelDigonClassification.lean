import MettapediaFourColor.CoreWheelLowNormalization

/-!
# The two lost facial incidences at each free wheel vertex

An exterior digon has two cluster vertices in its original triangle.
Independence of the rigid cluster forces a petal in that triangle, and
the petal's exact attachment law identifies the exterior vertex as its
free vertex. Its two actual digon darts are the two prescribed incidences.
-/
namespace FourColor.CoreWheelDigonClassification

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] [G.LocallyFinite]
  (rotation : Data G) (geometry : WheelGeometricDomain.Data rotation)
  {n : ℕ} (d : G.Dart) (degree : G.degree d.fst = n + 5)
  (profile : ∀ i : EvenWheelBoundaryReading.Index n,
    G.degree (EvenWheelBoundaryReading.petal rotation d i) = 6)
  (even : Even (n + 5))

local notation "P" => CoreWheelEntry.occurrence rotation geometry d degree profile even
local notation "q" => CoreWheelRemote.quotient P
local notation "H" => QuotientDartGeometry.carrier rotation geometry.triangular q
local notation "φ" => Hypermap.face (QuotientDartGeometry.original rotation)
local notation "a" i =>
  CoreWheelLowNormalization.originalDart rotation geometry d degree profile even i

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem outside_keep (v : V) (away : q v ≠ q (P).hub) (x : G.Dart)
    (source : x.fst = v) : QuotientDartGeometry.keep q x := by
  intro same
  have equal : v = x.snd := CoreRemoteQuotient.singleton q (P).hub
    (CoreWheelRemote.single_core P) away (by simpa only [source] using same)
  exact x.adj.ne (source.trans equal)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
include geometry in
theorem second_target (x : G.Dart) : (φ (φ x)).snd = x.fst :=
  (QuotientDigonDeletion.original_face_source rotation (φ (φ x))).symm.trans
    (congrArg (fun e : G.Dart => e.fst)
      (QuotientDartGeometry.triangular rotation geometry.triangular x))

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem middle_joined (x : {e : G.Dart // QuotientDartGeometry.keep q e})
    (away : q x.val.fst ≠ q (P).hub) (two : (H).face ((H).face x) = x) :
    q (φ x.val).fst = q (φ x.val).snd := by
  by_contra different
  have first : QuotientDartGeometry.keep q (φ x.val) := different
  have second : QuotientDartGeometry.keep q (φ (φ x.val)) := by
    have kept := outside_keep rotation geometry d degree profile even x.val.fst away
      (φ (φ x.val)).symm (second_target rotation geometry x.val)
    exact kept.symm
  have triangle : (H).face ((H).face ((H).face x)) = x := by
    apply Subtype.ext
    change (TriangleFaceRestriction.next φ (QuotientDartGeometry.keep q)
      (TriangleFaceRestriction.next φ (QuotientDartGeometry.keep q)
        (TriangleFaceRestriction.next φ (QuotientDartGeometry.keep q) x))).val = x.val
    simp only [TriangleFaceRestriction.next,dite_eq_left first,dite_eq_left second,
      QuotientDartGeometry.triangular rotation geometry.triangular,dite_eq_left x.property]
  rw [two] at triangle
  exact PairedDigonFaces.face_ne H (QuotientDartGeometry.plain rotation geometry.triangular q)
    (QuotientDartGeometry.loopless rotation geometry.triangular q) x triangle

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem free_of_petal (v : V) (away : q v ≠ q (P).hub)
    (i : EvenWheelBoundaryReading.Index n) (edge : G.Adj ((P).petal i) v) :
    v = (P).free i := by
  have notCluster : v ∉ (P).cluster := by
    intro member
    exact away ((JointWheelQuotient.quotient_eq_hub_iff
      (CoreWheelRemote.family P) (CoreWheelRemote.separated P) () v).mpr member)
  have notHub : v ≠ (P).hub := by intro same; exact notCluster (same ▸ (P).hub_mem_cluster)
  have notPetal : ∀ j, v ≠ (P).petal j := by
    intro j same
    exact notCluster (same ▸ (P).petal_mem_cluster j)
  rcases (P).attachments i v edge notHub notPetal with hat | free
  · exact False.elim (notCluster ((P).hat_mem_cluster hat))
  · exact free

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem outside_digon (x : {e : G.Dart // QuotientDartGeometry.keep q e})
    (away : q x.val.fst ≠ q (P).hub) (two : (H).face ((H).face x) = x) :
    ∃ i : EvenWheelBoundaryReading.Index n, x = (H).edge (a i) ∨ x = (H).face (a i) := by
  have joined := middle_joined rotation geometry d degree profile even x away two
  have clusterFirst : q (φ x.val).fst = q (P).hub := by
    rcases CoreWheelRemote.single_core P _ _ joined with equal | atCore
    · exact False.elim ((φ x.val).adj.ne equal)
    · exact atCore
  have clusterSecond : q (φ x.val).snd = q (P).hub := joined.symm.trans clusterFirst
  have firstMember : (φ x.val).fst ∈ (P).cluster :=
    (JointWheelQuotient.quotient_eq_hub_iff
      (CoreWheelRemote.family P) (CoreWheelRemote.separated P) () _).mp clusterFirst
  have secondMember : (φ x.val).snd ∈ (P).cluster :=
    (JointWheelQuotient.quotient_eq_hub_iff
      (CoreWheelRemote.family P) (CoreWheelRemote.separated P) () _).mp clusterSecond
  have petal : (∃ i, (φ x.val).fst = (P).petal i) ∨
      (∃ i, (φ x.val).snd = (P).petal i) := by
    by_cases first : ∃ i, (φ x.val).fst = (P).petal i
    · exact Or.inl first
    · apply Or.inr
      by_contra second
      exact (P).rigid_independent firstMember secondMember
        (by simpa only [not_exists] using first) (by simpa only [not_exists] using second)
        (φ x.val).adj
  rcases petal with ⟨i,atFirst⟩ | ⟨i,atSecond⟩
  · have target : x.val.snd = (P).petal i :=
      (QuotientDigonDeletion.original_face_source rotation x.val).symm.trans atFirst
    have edge : G.Adj ((P).petal i) x.val.fst := by simpa only [target] using x.val.adj.symm
    have free := free_of_petal rotation geometry d degree profile even x.val.fst away i edge
    refine ⟨i,Or.inl ?_⟩
    apply Subtype.ext
    apply SimpleGraph.Dart.ext
    exact Prod.ext free target
  · have edge : G.Adj ((P).petal i) x.val.fst := by
      have raw := (φ (φ x.val)).adj
      simpa only [QuotientDigonDeletion.original_face_source,
        second_target rotation geometry,atSecond] using raw
    have free := free_of_petal rotation geometry d degree profile even x.val.fst away i edge
    have back : φ (φ x.val) =
        CoreWheelNativeDigon.petalDart rotation geometry d degree profile even i := by
      apply SimpleGraph.Dart.ext
      exact Prod.ext
        ((QuotientDigonDeletion.original_face_source rotation (φ x.val)).trans atSecond)
        ((second_target rotation geometry x.val).trans free)
    have actual : x.val =
        φ (CoreWheelNativeDigon.petalDart rotation geometry d degree profile even i) :=
      (QuotientDartGeometry.triangular rotation geometry.triangular x.val).symm.trans
        (congrArg φ back)
    have guards := CoreWheelNativeDigon.face_guards rotation geometry d degree profile even i
    refine ⟨i,Or.inr ?_⟩
    apply Subtype.ext
    exact actual.trans (QuotientDigonDeletion.face_first rotation geometry.triangular q
      (CoreWheelNativeDigon.petalDart rotation geometry d degree profile even i)
      (CoreWheelNativeDigon.live rotation geometry d degree profile even i) guards.1).symm

end
end FourColor.CoreWheelDigonClassification
