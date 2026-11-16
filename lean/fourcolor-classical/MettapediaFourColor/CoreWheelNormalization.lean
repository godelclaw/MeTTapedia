import MettapediaFourColor.CoreWheelNativeDigon
import MettapediaFourColor.NativeDigonNormalization

/-!
# Source-supplied triangular normalization of a matched wheel

The literal retained-dart carrier has only digons and triangles. Removing
redundant digon edges terminates without changing the quotient adjacency
or its vertex labels. The resulting native map is planar, connected and
triangular, with an injective projection to actual retained source darts.
Its complete colouring reconstructs the same original wheel exterior.
No simplicity of the normalized edge set or continuation is assumed.
-/
namespace FourColor.CoreWheelNormalization

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} {W : Type*} {G : SimpleGraph V}
  (rotation : Data G) (tri : Triangular rotation) (q : V → W)

theorem short_faces :
    PairedDigonFaces.TwoOrThree (QuotientDartGeometry.carrier rotation tri q) := by
  let face := (QuotientDartGeometry.original rotation).face
  let keep : G.Dart → Prop := QuotientDartGeometry.keep q
  have cube : ∀ d, face (face (face d)) = d := QuotientDartGeometry.triangular rotation tri
  intro d
  have kept : keep d.val := d.property
  change TriangleFaceRestriction.next face keep (TriangleFaceRestriction.next face keep d) = d ∨
    TriangleFaceRestriction.next face keep (TriangleFaceRestriction.next face keep
      (TriangleFaceRestriction.next face keep d)) = d
  by_cases first : keep (face d.val)
  · by_cases second : keep (face (face d.val))
    · right
      apply Subtype.ext
      simp [TriangleFaceRestriction.next,first,second,cube,kept]
    · left
      apply Subtype.ext
      simp [TriangleFaceRestriction.next,first,second,cube,kept]
  · by_cases second : keep (face (face d.val))
    · left
      apply Subtype.ext
      simp [TriangleFaceRestriction.next,first,second,cube,kept]
    · have fixed : (QuotientDartGeometry.carrier rotation tri q).face d = d := by
        change TriangleFaceRestriction.next face keep d = d
        simp only [TriangleFaceRestriction.next,dite_eq_right first,dite_eq_right second]
      exact (PairedDigonFaces.face_ne _ (QuotientDartGeometry.plain rotation tri q)
        (QuotientDartGeometry.loopless rotation tri q) d fixed).elim

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [G.LocallyFinite]
  (geometry : WheelGeometricDomain.Data rotation)
  {n : ℕ} (d : G.Dart) (degree : G.degree d.fst = n + 5)
  (profile : ∀ i : EvenWheelBoundaryReading.Index n,
    G.degree (EvenWheelBoundaryReading.petal rotation d i) = 6)
  (even : Even (n + 5))

local notation "P" => CoreWheelEntry.occurrence rotation geometry d degree profile even
local notation "quotient" => CoreWheelRemote.quotient P
local notation "carrier" => QuotientDartGeometry.carrier rotation geometry.triangular quotient

abbrev Form := NativeDigonNormalization.Form (CoreWheelRemote.graph P) carrier
  (fun e => quotient e.val.fst)

theorem supplied (sphere : SphericalSixStarSupply.Sphere G rotation) :
    Nonempty ((CoreWheelRemote.graph P).Coloring Color) ∨
      Nonempty (Form rotation geometry d degree profile even) := by
  have geometry_proof := JointWheelCarrierPlanar.planar_and_faithful rotation
    geometry.triangular sphere (CoreWheelRemote.family P) (CoreWheelRemote.separated P)
    (CoreWheelNativeDigon.apart rotation geometry d degree profile even)
    (fun _ => CoreWheelNativeDigon.boundary rotation geometry d degree profile even)
  have onto := JointWheelCarrierPlanar.label_surjective rotation sphere
    (CoreWheelRemote.family P) (CoreWheelRemote.separated P)
  have inhabited : Nonempty {e : G.Dart // QuotientDartGeometry.keep quotient e} := by
    obtain ⟨e,_⟩ := onto (quotient d.fst)
    exact ⟨e⟩
  have exterior := JointWheelExterior.connected (CoreWheelRemote.family P)
    (CoreWheelRemote.separated P)
    (CoreWheelNativeDigon.apart rotation geometry d degree profile even) sphere.connected
    (fun _ => CoreWheelNativeDigon.boundary rotation geometry d degree profile even)
    (JointWheelCarrierPlanar.exterior_nonempty rotation
      (CoreWheelRemote.family P) (CoreWheelRemote.separated P))
  have connected := JointWheelCarrierConnected.connected (CoreWheelRemote.family P)
    (CoreWheelRemote.separated P) rotation geometry.triangular
    (CoreWheelNativeDigon.apart rotation geometry d degree profile even)
    sphere.cyclic exterior inhabited
  exact NativeDigonNormalization.normalize (CoreWheelRemote.graph P) carrier
    (fun e => quotient e.val.fst) (QuotientDartGeometry.label_node _ _ _) onto
    geometry_proof.2 (QuotientDartGeometry.realizes_adjacency _ _ _)
    (QuotientDartGeometry.plain _ _ _) (QuotientDartGeometry.loopless _ _ _)
    connected geometry_proof.1 (short_faces rotation geometry.triangular quotient)

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem strict_darts (F : Form rotation geometry d degree profile even) :
    Nat.card F.Dart < Nat.card G.Dart :=
  F.size_le.trans_lt (JointWheelQuotient.strict_darts
    (CoreWheelRemote.family P) (CoreWheelRemote.separated P) ())

theorem reconstruct (sphere : SphericalSixStarSupply.Sphere G rotation)
    (F : Form rotation geometry d degree profile even)
    (k : F.Dart → Color) (proper : F.map.GraphColoring k) :
    ∃ C : (CoreWheelRemote.graph P).Coloring Color, ∃ full : G.Coloring Color,
      (∀ e, C (quotient (F.projection e).val.fst) = k e) ∧
      (∀ v, (∀ j, v ≠ (P).petal j) → full v = C (quotient v)) := by
  have faithful := (JointWheelCarrierPlanar.planar_and_faithful rotation
    geometry.triangular sphere (CoreWheelRemote.family P) (CoreWheelRemote.separated P)
    (CoreWheelNativeDigon.apart rotation geometry d degree profile even)
    (fun _ => CoreWheelNativeDigon.boundary rotation geometry d degree profile even)).2
  obtain ⟨C,observed⟩ := NativeDigonNormalization.reconstruct
    (CoreWheelRemote.graph P) carrier (fun e => quotient e.val.fst) F
    (fun a b same => (faithful a b).mpr same) k proper
  refine ⟨C,JointWheelReconstruction.reconstruct (CoreWheelRemote.family P)
    (CoreWheelRemote.separated P) C,observed,?_⟩
  intro v not_petal
  exact JointWheelReconstruction.reconstruct_unchanged (CoreWheelRemote.family P)
    (CoreWheelRemote.separated P) C v (fun _ j => not_petal j)

end
end FourColor.CoreWheelNormalization
