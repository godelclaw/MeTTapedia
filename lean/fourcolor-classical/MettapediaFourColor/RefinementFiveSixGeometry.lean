import MettapediaFourColor.RefinementCurvatureFiveSix
import MettapediaFourColor.CubicDualGeometry
import Mettapedia.GraphTheory.FourColor.TriangularRefinementNeighbourhoods

/-!
# Spherical refinement of mixed pentagonal and hexagonal sources

Coarse connectivity, distinct incident cells and twelve pentagonal vertices
supply actual spherical geometry at every positive refinement frequency.
The resulting dual triangulation retains exactly the original odd corners.
-/

namespace FourColor.RefinementFiveSixGeometry

open Mettapedia.GraphTheory.FourColor
open TriangularRefinement TriangularCellSubdivision TriangularRefinementFaces
open TriangularRefinementConnectivity TriangularRefinementNeighbourhoods
open TriangularRefinementFaceLengths GoertzelV24TwoEdgeCutMinimality
open GoertzelV24FaceOrbitIncidence GoertzelV24RotationEdgeBridge
open GoertzelV24BridgelessFaceTwoSided

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {C : Type} [Fintype C] [DecidableEq C]
  (A : Coarse C) {k : ℕ} [NeZero k]
  (connected : (coarseGraph A).Connected)
  (distinct : CoarseNeighboursDistinct A)
  (short : ∀ q, (coarseFace A q).card = 5 ∨ (coarseFace A q).card = 6)
  (count : (RefinementCurvatureFiveSix.coarseFiveDarts A).card = 60)

include connected distinct short count

theorem source_class : BridgelessSphericalCubicMapData (map (k := k) A) where
  spherical := ⟨isCubic A, RefinementCurvatureFiveSix.euler A short count⟩
  primalConnected := TriangularRefinementConnectivity.connected A connected
  vertexRotationCyclic := vertexRotationCyclic A
  edgeBridgeFree := bridge_free A distinct short

theorem two : GoertzelV24OrbitFaceTwoSided.OrbitFacesTwoSided (map (k := k) A) :=
  BridgelessSphericalCubicMapData.orbitFacesTwoSided _
    (source_class A connected distinct short count)

abbrev rotation := CubicDualGeometry.dual (map (k := k) A)
  (two A connected distinct short count)

theorem geometry : EulerianSphere.Geometry
    (rotation (k := k) A connected distinct short count) :=
  CubicDualGeometry.geometry _ _ (source_class A connected distinct short count)

theorem degrees (v : OrbitFace (map (k := k) A)) :
    EulerianSphere.degree (rotation A connected distinct short count) v = 5 ∨
      EulerianSphere.degree (rotation A connected distinct short count) v = 6 := by
  obtain ⟨d, rfl⟩ := exists_dartOrbitFace_eq (map (k := k) A) v
  rw [CubicDualGeometry.degree_dart]
  exact TriangularRefinementFaceLengths.short_faces_of_coarse A short d

end
end FourColor.RefinementFiveSixGeometry
