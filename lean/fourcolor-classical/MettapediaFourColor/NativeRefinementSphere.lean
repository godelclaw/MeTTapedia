import MettapediaFourColor.NativeCoarseCurvature
import MettapediaFourColor.NativeCoarseConnectivity
import MettapediaFourColor.NativeCoarseNeighbours
import MettapediaFourColor.RefinementFiveSixGeometry

/-!
# Actual refinement spheres from native degree-five/six geometry

The original graph supplies its cells, mates, connectivity, corner degrees
and Euler balance. At every positive frequency these data construct an
actual spherical dual triangulation. The original degree-five corners
remain the only defects. A fan reduction is a separate operation.
-/

namespace FourColor.NativeTriangularCharts

open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open TriangularRefinement TriangularRefinementFaces TriangularRefinementFaceLengths
open EulerianSphere

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (geometry : Geometry R)
  (root : OrbitFace R → R.D) (root_face : ∀ f, dartOrbitFace R (root f) = f)
  (short : ∀ v, degree R v = 5 ∨ degree R v = 6)
  {k : ℕ} [NeZero k]

include short

theorem refined_source_class : BridgelessSphericalCubicMapData
    (map (k := k) (coarse R geometry root root_face)) := by
  apply RefinementFiveSixGeometry.source_class
  · exact coarse_connected R geometry root root_face
  · apply coarse_neighbours_distinct R geometry root root_face
    intro v
    rcases short v with h | h <;> omega
  · intro q
    rw [coarse_face_card]
    exact short _
  · exact coarse_five_darts_sixty R geometry root root_face short

theorem refined_two : GoertzelV24OrbitFaceTwoSided.OrbitFacesTwoSided
    (map (k := k) (coarse R geometry root root_face)) :=
  GoertzelV24BridgelessFaceTwoSided.BridgelessSphericalCubicMapData.orbitFacesTwoSided _
    (refined_source_class R geometry root root_face short)

abbrev refinement := CubicDualGeometry.dual
  (map (k := k) (coarse R geometry root root_face))
  (refined_two R geometry root root_face short)

theorem refined_geometry : Geometry (refinement (k := k) R geometry root root_face short) :=
  CubicDualGeometry.geometry _ _ (refined_source_class R geometry root root_face short)

theorem refined_degrees (v : OrbitFace (map (k := k) (coarse R geometry root root_face))) :
    degree (refinement R geometry root root_face short) v = 5 ∨
      degree (refinement R geometry root root_face short) v = 6 := by
  obtain ⟨d, rfl⟩ := exists_dartOrbitFace_eq _ v
  rw [CubicDualGeometry.degree_dart]
  apply short_faces_of_coarse
  intro q
  rw [coarse_face_card]
  exact short _

theorem refined_corner_degree (q : OrbitFace R × Fin 3) :
    degree (refinement (k := k) R geometry root root_face short)
        (dartOrbitFace (map (coarse R geometry root root_face)) (corner q)) =
      degree R (R.vertOf (chart R geometry root root_face q)) := by
  rw [CubicDualGeometry.degree_dart, corner_card, coarse_face_card]

end
end FourColor.NativeTriangularCharts
