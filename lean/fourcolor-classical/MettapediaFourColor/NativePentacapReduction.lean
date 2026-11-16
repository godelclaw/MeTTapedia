import MettapediaFourColor.NativePentacapDiamond
import Mettapedia.GraphTheory.FourColor.GoertzelV24RotationTaitPotential

/-!
# Actual strict diamond reduction supplied by an unfilled source five-cycle

The source geometry supplies the shared diamond in the literal dual.
Its replacement is a smaller spherical bridgeless cubic map. A complete
colouring of that map reconstructs a complete source dual colouring,
which integrates to a proper four-colouring of the original sphere.
The existing joint-profile finite base is retained explicitly.
-/
namespace FourColor.NativePentacapReduction

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24TwoEdgeCutMinimality GoertzelV24OrbitFaceCurvatureBulk
open GoertzelV24RotationSystemPrimalGraphBacking GoertzelV24VertexSideReassembly
open GoertzelV24DeletedRegionRotationSplice
open NativeTriangularDual

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

private theorem cubic_dart_count {W F : Type} [Fintype W] [DecidableEq W]
    [Fintype F] [DecidableEq F] (S : RotationSystem W F) (cubic : S.IsCubic) :
    Fintype.card S.D = 3 * Fintype.card W := by
  calc
    _ = ∑ v : W, (S.dartsAt v).card :=
      (PlanePatchCurvature.sum_degrees (RS := S)).symm
    _ = ∑ _v : W, 3 := Finset.sum_congr rfl (fun v _ => cubic v)
    _ = _ := by simp [Nat.mul_comm]

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)

local notation "R" => rotation.toRotationSystem
local notation "N" => native rotation sphere
local notation "H" => graph rotation sphere
local notation "D" => data rotation sphere (NativeFiveSixDual.low degrees)
local notation "P" => primalDartEquiv N (simple rotation sphere (NativeFiveSixDual.low degrees))
local instance dualAdj : DecidableRel (H).Adj := Classical.decRel _

include sphere degrees in
theorem original_colourable (tait : RotationSystemTaitColorable (D).toRotationSystem) :
    G.Colorable 4 := by
  have original : RotationSystemTaitColorable N :=
    (rotationSystemTaitColorable_iff_of_dartEquiv N (D).toRotationSystem P (Equiv.refl _)
      (primalDartEquiv_alpha _ _) (fun _ => rfl)).mpr tait
  obtain ⟨colouring,proper⟩ := original
  have connected : (rotationPrimalGraph R).Connected := by
    simpa only [EulerianSimpleColouring.primal] using sphere.connected
  have result := GoertzelV24RotationTaitPotential.colorable_four_of_dualTaitColoring R
    (two rotation sphere) (NativeTriangularDual.connected rotation sphere)
    connected sphere.euler (native_geometry rotation sphere).spherical.cubic colouring proper
  simpa only [EulerianSimpleColouring.primal] using result

namespace Diamond

abbrev sourceGeometry := graph_geometry rotation sphere (NativeFiveSixDual.low degrees)

theorem minimum : GoertzelV24WeightedOrbitFaceCorridor.OrbitFaceMinimumFive
    (D).toRotationSystem := by
  intro face
  have geometry := sourceGeometry rotation sphere degrees
  have twoSided := GoertzelV24BridgelessFaceTwoSided.orbitFacesTwoSided_of_edgeBridgeFree
    (D).toRotationSystem geometry.spherical geometry.primalConnected
    geometry.vertexRotationCyclic geometry.edgeBridgeFree
  rw [GoertzelV24OrbitFaceTwoSided.orbitFaceBoundarySimple_of_twoSided
    (D).toRotationSystem twoSided face]
  obtain ⟨d,rfl⟩ := exists_dartOrbitFace_eq (D).toRotationSystem face
  rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit]
  rcases NativeFiveSixDual.periods rotation sphere degrees d with five | six <;> omega

def deleted (root : (H).Dart) : Finset (OrbitFace R) :=
  PentagonalDiamondPatch.Tangle.Recognition.deleted D root

local instance keptVertexFintype (root : (H).Dart) :
    Fintype {v : OrbitFace R // deletedRegionKeep (deleted rotation sphere degrees root) v} :=
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype _

def inside (root : (H).Dart) (faces : PentagonalDiamond.FaceLengths D root) :=
  PentagonalDiamondPatch.Tangle.Recognition.rootIn D root
    (PentagonalDiamondPatch.Tangle.FaceReduction.cubic D
      (sourceGeometry rotation sphere degrees)) faces

def occurrence (root : (H).Dart) (faces : PentagonalDiamond.FaceLengths D root) :
    OpenTangleIsomorphism.Iso PentagonalDiamondPatch.Tangle.piece
      (GoertzelV24OpenTangleComposition.OpenTangleData.ofVertexSide (D).toRotationSystem
        (PentagonalDiamondPatch.Tangle.Recognition.keep D root)
        (inside rotation sphere degrees root faces)) :=
  PentagonalDiamondPatch.Tangle.FaceReduction.recognized D root faces
    (sourceGeometry rotation sphere degrees) (minimum rotation sphere degrees)
    (NativeFiveSixDual.cyclic_five rotation sphere degrees)

def outside (root : (H).Dart) (faces : PentagonalDiamond.FaceLengths D root) :=
  (SixPortTreeReplacement.Embedded.ports PentagonalDiamondPatch.Tangle.scheme D
    (deleted rotation sphere degrees root) (inside rotation sphere degrees root faces)
    (occurrence rotation sphere degrees root faces) 0).1

def smaller (root : (H).Dart) (faces : PentagonalDiamond.FaceLengths D root) :=
  SixPortTreeReplacement.Embedded.smaller PentagonalDiamondPatch.Tangle.scheme D
    (deleted rotation sphere degrees root) (outside rotation sphere degrees root faces)
    (inside rotation sphere degrees root faces) (occurrence rotation sphere degrees root faces)

include sphere degrees in
theorem strict_reduction (root : (H).Dart) (faces : PentagonalDiamond.FaceLengths D root) :
    Fintype.card (smaller rotation sphere degrees root faces).D + 24 = Fintype.card G.Dart ∧
    Fintype.card (smaller rotation sphere degrees root faces).D < Fintype.card G.Dart ∧
    BridgelessSphericalCubicMapData (smaller rotation sphere degrees root faces) ∧
    (RotationSystemTaitColorable (smaller rotation sphere degrees root faces) → G.Colorable 4) := by
  have geometry := sourceGeometry rotation sphere degrees
  have twoSided := GoertzelV24BridgelessFaceTwoSided.orbitFacesTwoSided_of_edgeBridgeFree
    (D).toRotationSystem geometry.spherical geometry.primalConnected
    geometry.vertexRotationCyclic geometry.edgeBridgeFree
  have result := PentagonalDiamondPatch.Tangle.FaceReduction.strict_reduction_of_face_pattern
    D root faces geometry (minimum rotation sphere degrees)
    (NativeFiveSixDual.cyclic_five rotation sphere degrees) twoSided
  have targetGeometry : BridgelessSphericalCubicMapData
      (smaller rotation sphere degrees root faces) := result.2.2.1
  have lifting : RotationSystemTaitColorable (smaller rotation sphere degrees root faces) →
      RotationSystemTaitColorable (D).toRotationSystem := result.2.2.2
  have targetCount := cubic_dart_count (smaller rotation sphere degrees root faces)
    targetGeometry.spherical.cubic
  have sourceCount : Nat.card G.Dart = 3 * Nat.card (OrbitFace R) := by
    have count := cubic_dart_count (D).toRotationSystem geometry.spherical.cubic
    simp only [← Nat.card_eq_fintype_card] at count
    exact (Nat.card_congr P).trans count
  have vertexLoss : Nat.card
      ({v : OrbitFace R // deletedRegionKeep (deleted rotation sphere degrees root) v} ⊕ Fin 4)
      + 8 = Nat.card (OrbitFace R) := by
    have originalCount := result.1
    simp only [← Nat.card_eq_fintype_card] at originalCount
    exact originalCount
  have loss : Fintype.card (smaller rotation sphere degrees root faces).D + 24 =
      Fintype.card G.Dart := by
    simp only [← Nat.card_eq_fintype_card] at targetCount sourceCount vertexLoss ⊢
    omega
  exact ⟨loss,by omega,targetGeometry,fun c =>
    original_colourable rotation sphere degrees (lifting c)⟩

/-- An actual constructed smaller carrier and its complete reconstruction. -/
def Supplied : Prop :=
  ∃ root : (H).Dart, ∃ faces : PentagonalDiamond.FaceLengths D root,
    Fintype.card (smaller rotation sphere degrees root faces).D + 24 = Fintype.card G.Dart ∧
    Fintype.card (smaller rotation sphere degrees root faces).D < Fintype.card G.Dart ∧
    BridgelessSphericalCubicMapData (smaller rotation sphere degrees root faces) ∧
    (RotationSystemTaitColorable (smaller rotation sphere degrees root faces) → G.Colorable 4)

include sphere degrees in
theorem from_unfilled (C : cycleGraph 5 ↪g G)
    (unfilled : ¬ ∃ v : V, G.degree v = 5 ∧ ∀ i, G.Adj v (C i)) :
    Supplied rotation sphere degrees := by
  obtain ⟨root,faces⟩ := NativePentacapDiamond.from_unfilled rotation sphere degrees C unfilled
  exact ⟨root,faces,strict_reduction rotation sphere degrees root faces⟩

end Diamond
end
end FourColor.NativePentacapReduction
