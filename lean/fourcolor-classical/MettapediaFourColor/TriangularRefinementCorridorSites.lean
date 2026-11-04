import MettapediaFourColor.TriangularRefinementInteriorSites
import MettapediaFourColor.TriangularRefinementCorridorDarts
import MettapediaFourColor.TriangularRefinementCorridorCentres
import MettapediaFourColor.FanHoleSiteRotation

/-!
# Actual fan holes along a refined matching edge

The explicit two-centre pattern supplies native fan sites, including the
initial centre on a coarse seam. Every site's cyclic boundary is proved
injective from the four surrounding coarse corner labels.
-/

namespace FourColor.TriangularRefinementCoordinates

open Mettapedia.GraphTheory.FourColor
open TriangularCellSubdivision TriangularRefinementFaces
open FanHoleSite GoertzelV24FaceOrbitIncidence

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {C V : Type} [Fintype C] [DecidableEq C] [DecidableEq V]
  {A : TriangularRefinement.Coarse C} {k : ℕ} [NeZero k]
  (two : GoertzelV24OrbitFaceTwoSided.OrbitFacesTwoSided (TriangularRefinement.map (k := k) A))
  (L : Labels (V := V) A) (c : C)

theorem first_corridor_boundary
    (distinct : Function.Injective (fun s => L.vertex (c,s)))
    (edgeDistinct : Function.Injective (edgeCorners L c 2))
    (i : ℕ) (h : i+1 < k) :
    Function.Injective (FanHoleStar.neighbour (n := 6)
      (CubicDualGeometry.dual (TriangularRefinement.map (k := k) A) two)
      (c,(down k i 0 (by omega),2))) := by
  by_cases positive : 0 < i
  · exact first_row_neighbours_distinct two L c distinct i h positive
  · have zero : i = 0 := by omega
    subst i
    apply hex_boundary_of_rotated
      (CubicDualGeometry.dual (TriangularRefinement.map (k := k) A) two)
      (c,(down k 0 0 (by omega),2)) (down_period A c 0 0 _ 2)
    change Function.Injective (FanHoleStar.neighbour (n := 6)
      (CubicDualGeometry.dual (TriangularRefinement.map (k := k) A) two)
      ((TriangularRefinement.map (k := k) A).phi (c,(down k 0 0 (by omega),2))))
    rw [phi_down_two]
    have eq : (up k 0 0 (by omega),(2 : Fin 3)) =
        boundaryDart 2 (⟨k-1,by omega⟩ : Fin k) := by
      simp [boundaryDart_two,reverse]
    rw [eq]
    exact boundary_neighbours_distinct two L c 2 _ (by dsimp; omega) edgeDistinct

theorem second_corridor_boundary
    (edgeDistinct : Function.Injective (edgeCorners L c 0))
    (i : ℕ) (h : i+2 < k) :
    Function.Injective (FanHoleStar.neighbour (n := 6)
      (CubicDualGeometry.dual (TriangularRefinement.map (k := k) A) two)
      (c,(down k (i+1) 0 (by omega),0))) := by
  apply hex_boundary_of_rotated
    (CubicDualGeometry.dual (TriangularRefinement.map (k := k) A) two)
    (c,(down k (i+1) 0 (by omega),0)) (down_period A c (i+1) 0 _ 0)
  change Function.Injective (FanHoleStar.neighbour (n := 6)
      (CubicDualGeometry.dual (TriangularRefinement.map (k := k) A) two)
    ((TriangularRefinement.map (k := k) A).phi (c,(down k (i+1) 0 (by omega),0))))
  rw [phi_down_zero]
  change Function.Injective (FanHoleStar.neighbour (n := 6)
      (CubicDualGeometry.dual (TriangularRefinement.map (k := k) A) two)
    (c,boundaryDart 0 (⟨i+2,by omega⟩ : Fin k)))
  exact boundary_neighbours_distinct two L c 0 _ (by dsimp; omega) edgeDistinct

variable (m : ℕ) [NeZero m]

def corridorSite
    (two : GoertzelV24OrbitFaceTwoSided.OrbitFacesTwoSided (TriangularRefinement.map (k := 3*m) A))
    (distinct : Function.Injective (fun s => L.vertex (c,s)))
    (edgeDistinct : ∀ s : Fin 3, Function.Injective (edgeCorners L c s))
    (j : Fin m) (second : Bool) :
    Site (CubicDualGeometry.dual (TriangularRefinement.map (k := 3*m) A) two) where
  hexagon := true
  dart := corridorDart m c j second
  arity := by
    cases second <;> change EulerianSphere.degree _ (dartOrbitFace _ _) = 6
    all_goals rw [CubicDualGeometry.degree_dart]
    all_goals exact TriangularRefinementFaceLengths.down_six A _ _ _ _ _
  boundary := by
    have bound := j.isLt
    cases second
    · exact first_corridor_boundary two L c distinct (edgeDistinct 2) (3*j.val) (by omega)
    · exact second_corridor_boundary two L c (edgeDistinct 0) (3*j.val) (by omega)

end
end FourColor.TriangularRefinementCoordinates
