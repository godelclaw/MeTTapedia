import MettapediaFourColor.NativeBandSourceEdges

/-!
# Strict shortening of an original sphere along its actual band cells

Both caps and all source edges come from the native cell occurrence. The
compensated fold then supplies a smaller spherical map and reconstructs
every complete colouring, fixing each original retained cap vertex.
The dart difference is measured against the actual original simple graph.
-/
namespace FourColor.NativeBandSource
open SimpleGraph Equiv Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalOverlap CylinderDarts BandStarGeometry
open NativeBandCells.Cells GoertzelV24FaceDualConnectedness

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V I : Type*} [Fintype V] [DecidableEq V]
  [Fintype I] [DecidableEq I] {G : SimpleGraph V} {rotation : Data G}
  {c : Equiv.Perm I} {k p : ℕ} (s : NativeBandCells.Cells G rotation c (k+2*p))
  (noFixed : ∀ i, c i ≠ i) (interior : 0 < k+2*p) (tri : Triangular rotation)
  (cyclic : rotation.IsVertexwiseCyclic) (noDouble : ∀ i, c (c i) ≠ i)
  (root : I) (columns : ∀ i j, c.SameCycle i j)
  (sphere : SphericalSixStarSupply.Sphere G rotation) (low : ∀ v, 4 ≤ G.degree v)

local notation "R" => capSystem s noFixed interior tri cyclic noDouble root columns
local notation "C" => caps s noFixed interior tri cyclic noDouble root columns sphere low
local notation "equivalence" => vertexEquiv s noFixed interior tri cyclic noDouble root columns sphere
local notation "cut" => s.occurrence noFixed interior tri cyclic noDouble root columns

abbrev targetSystem := CappedBand.system c R (CappedBandTwist.twisted c R C p) k root noFixed

def reductionHom : G →g rotationPrimalGraph
    (targetSystem s noFixed interior tri cyclic noDouble root columns sphere low) :=
  (CappedBandTwist.hom c R C root noFixed k p).comp
    (originalHom s noFixed interior tri cyclic noDouble root columns sphere low)

def reconstruct {α : Type*}
    (colouring : (rotationPrimalGraph
      (targetSystem s noFixed interior tri cyclic noDouble root columns sphere low)).Coloring α) :
    G.Coloring α := .mk
  (fun v => colouring (reductionHom s noFixed interior tri cyclic noDouble root columns sphere low v))
  (fun edge => colouring.valid
    ((reductionHom s noFixed interior tri cyclic noDouble root columns sphere low).map_adj edge))

theorem cap_fixed {α : Type*}
    (colouring : (rotationPrimalGraph
      (targetSystem s noFixed interior tri cyclic noDouble root columns sphere low)).Coloring α)
    (side : Bool) (v : Region s noFixed interior tri cyclic noDouble root columns side) :
    reconstruct s noFixed interior tri cyclic noDouble root columns sphere low colouring v.val =
      colouring (.inl ⟨side,v⟩) := by
  have source : (equivalence).symm v.val = .inl ⟨side,v⟩ :=
    (equivalence).symm_apply_eq.mpr rfl
  change colouring (CappedBandTwist.map c R C k p ((equivalence).symm v.val)) = _
  rw [source]
  rfl

theorem output_geometry : EulerianSphere.Geometry
    (targetSystem s noFixed interior tri cyclic noDouble root columns sphere low) :=
  CappedBandTwist.target_geometry c R C root noFixed k p

include sphere low in
theorem actual_source_darts : Fintype.card G.Dart =
    Fintype.card (CappedBand.Dart (I := I) R (k+2*p)) := by
  have originalBalance : Fintype.card G.Dart+12 = 6*Fintype.card V := by
    have euler := sphere.euler
    have faces := EulerianSphere.dart_count rotation.toRotationSystem
      (EulerianSphere.ofSimple rotation sphere)
    have edges := rotation.toRotationSystem.card_darts_eq_twice_card_edges
    change Fintype.card G.Dart =
      3*Fintype.card (GoertzelV24FaceOrbitIncidence.OrbitFace rotation.toRotationSystem) at faces
    change Fintype.card G.Dart = 2*Fintype.card G.edgeSet at edges
    change (Fintype.card V : ℤ)-Fintype.card G.edgeSet+
      Fintype.card (GoertzelV24FaceOrbitIncidence.OrbitFace rotation.toRotationSystem) = 2 at euler
    omega
  have balance : Fintype.card (CappedBand.Dart (I := I) R (k+2*p))+12 =
      6*Fintype.card V := by
    calc
      _ = 6*Fintype.card (CappedBand.Vertex (k+2*p)
          (fun side => ↥((cut).region side : Set V)) I) :=
        CappedBand.dart_vertex_balance c R C (k+2*p)
      _ = _ := by
        apply congrArg (6*·)
        apply Fintype.card_congr
        exact (equivalence)
  omega

theorem exact_dart_drop :
    Fintype.card (targetSystem s noFixed interior tri cyclic noDouble root columns sphere low).D+
      12*p*Fintype.card I = Fintype.card G.Dart := by
  rw [actual_source_darts s noFixed interior tri cyclic noDouble root columns sphere low]
  exact CappedBandTwist.exact_dart_drop c R C root noFixed k p

theorem strict_darts (pairs : 0 < p) :
    Fintype.card (targetSystem s noFixed interior tri cyclic noDouble root columns sphere low).D <
      Fintype.card G.Dart := by
  have count := exact_dart_drop s noFixed interior tri cyclic noDouble root columns sphere low
  have width : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨root⟩
  have decrease : 0 < 12*p*Fintype.card I := by positivity
  omega

end
end FourColor.NativeBandSource
