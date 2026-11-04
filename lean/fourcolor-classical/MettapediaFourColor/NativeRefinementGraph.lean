import MettapediaFourColor.NativeJoinedCorridors

/-! # The native refinement graph with its geometric parameters fixed -/

namespace FourColor.NativeTriangularCharts

open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (geometry : Geometry R)
  (root : OrbitFace R → R.D) (root_face : ∀ f, dartOrbitFace R (root f) = f)
  (k : ℕ) [NeZero k]
  (two : GoertzelV24OrbitFaceTwoSided.OrbitFacesTwoSided
    (TriangularRefinement.map (k := k) (coarse R geometry root root_face)))

abbrev refinementGraph : SimpleGraph
    (OrbitFace (TriangularRefinement.map (k := k) (coarse R geometry root root_face))) :=
  rotationPrimalGraph (CubicDualGeometry.dual
    (TriangularRefinement.map (k := k) (coarse R geometry root root_face)) two)

end
end FourColor.NativeTriangularCharts
