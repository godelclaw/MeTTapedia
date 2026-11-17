import MettapediaFourColor.CoreWheelNormalization
import MettapediaFourColor.NativeFacialDegree

/-!
# Source-supplied wheel normalization with exact facial counts

The same geometric wheel carrier admits a triangular normal form which
retains a label-preserving correspondence with all its original triangular
faces. Its actual native degrees are exact source-face incidence counts.
Deriving the original twelve-total-odd budget still requires the wheel's
local source-face classification.
-/
namespace FourColor.CoreWheelFacialNormalization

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

abbrev Form := NativeFacialNormalization.Form (CoreWheelRemote.graph P) H
  (fun e => q e.val.fst)

theorem supplied (sphere : SphericalSixStarSupply.Sphere G rotation) :
    Nonempty ((CoreWheelRemote.graph P).Coloring Color) ∨
      Nonempty (Form rotation geometry d degree profile even) := by
  have geometry_proof := JointWheelCarrierPlanar.planar_and_faithful rotation
    geometry.triangular sphere (CoreWheelRemote.family P) (CoreWheelRemote.separated P)
    (CoreWheelNativeDigon.apart rotation geometry d degree profile even)
    (fun _ => CoreWheelNativeDigon.boundary rotation geometry d degree profile even)
  have onto := JointWheelCarrierPlanar.label_surjective rotation sphere
    (CoreWheelRemote.family P) (CoreWheelRemote.separated P)
  have inhabited : Nonempty {e : G.Dart // QuotientDartGeometry.keep q e} := by
    obtain ⟨e,_⟩ := onto (q d.fst)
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
  exact NativeFacialNormalization.normalize (CoreWheelRemote.graph P) H
    (fun e => q e.val.fst) (QuotientDartGeometry.label_node _ _ _) onto
    geometry_proof.2 (QuotientDartGeometry.realizes_adjacency _ _ _)
    (QuotientDartGeometry.plain _ _ _) (QuotientDartGeometry.loopless _ _ _)
    connected geometry_proof.1 (CoreWheelNormalization.short_faces rotation geometry.triangular q)

variable (F : Form rotation geometry d degree profile even)
local instance : Finite F.Dart := F.finite
local instance : Fintype F.Dart := Fintype.ofFinite _
local instance : DecidableEq F.Dart := F.decEq
local instance : Fintype (CoreWheelRemote.Vertex P) := Fintype.ofFinite _
local instance : DecidableEq (CoreWheelRemote.Vertex P) := Classical.decEq _
local instance : DecidableRel (CoreWheelRemote.graph P).Adj := fun _ _ => Classical.propDecidable _

theorem native_degree (sphere : SphericalSixStarSupply.Sphere G rotation)
    (outer point : F.Dart) :
    EulerianSphere.degree (NativeTriangularRealization.rotation F.toForm outer)
      ((NativeTriangularRealization.rotation F.toForm outer).vertOf point) =
      Nat.card {x : {e : G.Dart // QuotientDartGeometry.keep q e} //
        (H).face ((H).face ((H).face x)) = x ∧
          q x.val.fst = q (F.projection point).val.fst} := by
  have faithful := (JointWheelCarrierPlanar.planar_and_faithful rotation
    geometry.triangular sphere (CoreWheelRemote.family P) (CoreWheelRemote.separated P)
    (CoreWheelNativeDigon.apart rotation geometry d degree profile even)
    (fun _ => CoreWheelNativeDigon.boundary rotation geometry d degree profile even)).2
  exact NativeFacialDegree.degree_count F faithful outer point

end
end FourColor.CoreWheelFacialNormalization
