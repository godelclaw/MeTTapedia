import MettapediaFourColor.TriangularRefinementBoundarySites

/-!
# Native hexagonal fan sites inside a coarse triangular cell

The first row of interior points has an explicit six-neighbour orbit.
Distinct coarse corner labels make those six actual neighbours distinct,
uniformly in both position and refinement frequency.
-/

namespace FourColor.TriangularRefinementCoordinates

open Mettapedia.GraphTheory.FourColor
open TriangularCellSubdivision TriangularRefinementFaces GoertzelV24FaceOrbitIncidence

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {C V : Type} [Fintype C] [DecidableEq C] [DecidableEq V]
  {A : TriangularRefinement.Coarse C} {k : ℕ} [NeZero k]

def pointReading (vertices : Fin 3 → V) (k : ℕ) (p : ℕ × ℕ) (v : V) : ℕ :=
  (k-p.1-p.2)*weight (vertices 0) v + p.1*weight (vertices 1) v + p.2*weight (vertices 2) v

theorem pointReading_injective (vertices : Fin 3 → V)
    (distinct : Function.Injective vertices) (k : ℕ) :
    Function.Injective (pointReading vertices k) := by
  intro p q same
  have x := congrFun same (vertices 1)
  have y := congrFun same (vertices 2)
  simp [pointReading,weight,distinct.eq_iff] at x y
  exact Prod.ext x y

def firstRowNeighbour (i : ℕ) (r : Fin 6) : ℕ × ℕ :=
  match r.val with
  | 0 => (i+1,0)
  | 1 => (i,0)
  | 2 => (i-1,1)
  | 3 => (i-1,2)
  | 4 => (i,2)
  | _ => (i+1,1)

theorem firstRowNeighbour_injective (i : ℕ) (positive : 0 < i) :
    Function.Injective (firstRowNeighbour i) := by
  intro r s same
  fin_cases r <;> fin_cases s <;> simp [firstRowNeighbour,Prod.mk.injEq] at same ⊢ <;> omega

theorem first_row_neighbour_reading (L : Labels (V := V) A) (c : C) (i : ℕ)
    (h : i+1 < k) (positive : 0 < i) (r : Fin 6) :
    neighbourReading L (c,(down k i 0 (by omega),2)) r.val =
      pointReading (fun s => L.vertex (c,s)) k (firstRowNeighbour i r) := by
  funext v
  have pred : i-1+1 = i := by omega
  fin_cases r
  all_goals unfold neighbourReading
  all_goals simp only [pow_succ',pow_zero,Equiv.Perm.mul_apply,Equiv.Perm.one_apply]
  · rfl
  · rw [phi_down_two]
    rfl
  · rw [phi_down_two,phi_up_two A c _ _ _ positive]
    simp [reading,localReading,point,pointReading,firstRowNeighbour,down,pred]
  · rw [phi_down_two,phi_up_two A c _ _ _ positive,phi_down_one]
    simp [reading,localReading,point,pointReading,firstRowNeighbour,up,pred]
  · rw [phi_down_two,phi_up_two A c _ _ _ positive,phi_down_one,
      phi_up_one A c _ _ _ (by omega)]
    simp [reading,localReading,point,pointReading,firstRowNeighbour,down,pred]
  · rw [phi_down_two,phi_up_two A c _ _ _ positive,phi_down_one,
      phi_up_one A c _ _ _ (by omega),phi_down_zero]
    simp [reading,localReading,point,pointReading,firstRowNeighbour,up,pred]

theorem first_row_neighbours_distinct
    (two : GoertzelV24OrbitFaceTwoSided.OrbitFacesTwoSided (TriangularRefinement.map (k := k) A))
    (L : Labels (V := V) A) (c : C) (distinct : Function.Injective (fun s => L.vertex (c,s)))
    (i : ℕ) (h : i+1 < k) (positive : 0 < i) :
    Function.Injective (FanHoleStar.neighbour (n := 6)
      (CubicDualGeometry.dual (TriangularRefinement.map (k := k) A) two)
      (c,(down k i 0 (by omega),2))) := by
  intro r s same
  have readings := congrArg (faceReading L) same
  rw [dual_neighbour_reading,dual_neighbour_reading,
    first_row_neighbour_reading L c i h positive,
    first_row_neighbour_reading L c i h positive] at readings
  exact firstRowNeighbour_injective i positive
    (pointReading_injective (fun s => L.vertex (c,s)) distinct k readings)

end
end FourColor.TriangularRefinementCoordinates
