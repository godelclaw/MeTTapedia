import MettapediaFourColor.TriangularRefinementBoundaryWord
import MettapediaFourColor.CubicDualGeometry
import MettapediaFourColor.FanHoleSite
import Mettapedia.GraphTheory.FourColor.TriangularRefinementFaceLengths

/-!
# Native hexagonal fan sites supplied along coarse edges

Distinct corners of the two incident triangles imply six distinct actual
neighbours after refinement. The resulting site contains its real dart,
degree and cyclic boundary, ready for the simultaneous fan construction.
-/

namespace FourColor.TriangularRefinementCoordinates

open Mettapedia.GraphTheory.FourColor
open TriangularCellSubdivision TriangularRefinementFaces
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {C V : Type} [Fintype C] [DecidableEq C] [DecidableEq V]
  {A : TriangularRefinement.Coarse C} {k : ℕ} [NeZero k]
  (two : GoertzelV24OrbitFaceTwoSided.OrbitFacesTwoSided
    (TriangularRefinement.map (k := k) A))

theorem dual_neighbour_reading (L : Labels (V := V) A)
    (d : TriangularRefinement.Dart C k) (r : Fin 6) :
    faceReading L (FanHoleStar.neighbour
      (CubicDualGeometry.dual (TriangularRefinement.map (k := k) A) two) d r) =
      neighbourReading L d r.val := by
  change faceReading L (dartOrbitFace (TriangularRefinement.map (k := k) A)
    ((TriangularRefinement.map (k := k) A).alpha
      (((TriangularRefinement.map (k := k) A).phi ^ r.val) d))) = _
  rw [dartOrbitFace_alpha_eq_dartOrbitFace_rho]
  rfl

theorem boundary_neighbours_distinct (L : Labels (V := V) A) (c : C) (s : Fin 3)
    (t : Fin k) (positive : 0 < t.val)
    (distinct : Function.Injective (edgeCorners L c s)) :
    Function.Injective (FanHoleStar.neighbour (n := 6)
      (CubicDualGeometry.dual (TriangularRefinement.map (k := k) A) two)
      (c,boundaryDart s t)) := by
  intro r q same
  have readings := congrArg (faceReading L) same
  rw [dual_neighbour_reading,dual_neighbour_reading,
    boundary_neighbour_word L c s t positive,
    boundary_neighbour_word L c s t positive] at readings
  exact edgeNeighbourWord_injective (edgeCorners L c s) distinct k t.val positive readings

def boundarySite (L : Labels (V := V) A) (c : C) (s : Fin 3)
    (t : Fin k) (positive : 0 < t.val)
    (distinct : Function.Injective (edgeCorners L c s)) :
    FanHoleSite.Site (CubicDualGeometry.dual (TriangularRefinement.map (k := k) A) two) where
  hexagon := true
  dart := (c,boundaryDart s t)
  arity := by
    change EulerianSphere.degree _ (dartOrbitFace _ _) = 6
    rw [CubicDualGeometry.degree_dart]
    exact TriangularRefinementFaceLengths.boundary_six A c s t positive
  boundary := boundary_neighbours_distinct two L c s t positive distinct

end
end FourColor.TriangularRefinementCoordinates
