import MettapediaFourColor.RefinementVertexCases
import MettapediaFourColor.TriangularFlipEar

/-! # Distinct native neighbours at every interior triangular-grid point -/
namespace FourColor.TriangularRefinementCoordinates
open Mettapedia.GraphTheory.FourColor EulerianSphere TriangularFlip
open TriangularCellSubdivision TriangularRefinementFaces GoertzelV24FaceOrbitIncidence
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {C V : Type} [Fintype C] [DecidableEq C] [DecidableEq V]
  {A : TriangularRefinement.Coarse C} {k : ℕ} [NeZero k]

def interiorNeighbour (i j : ℕ) (r : Fin 6) : ℕ × ℕ :=
  let p := firstRowNeighbour i r
  (p.1,p.2+j)

theorem interiorNeighbour_injective (i j : ℕ) (positive : 0 < i) :
    Function.Injective (interiorNeighbour i j) := by
  intro r s same
  apply firstRowNeighbour_injective i positive
  have first := congrArg Prod.fst same
  have second := congrArg Prod.snd same
  exact Prod.ext first (Nat.add_right_cancel second)

theorem interior_neighbour_reading (L : Labels (V := V) A) (c : C) (i j : ℕ)
    (h : i+j+1 < k) (positive : 0 < i) (r : Fin 6) :
    neighbourReading L (c,(down k i j h,2)) r.val =
      pointReading (fun s => L.vertex (c,s)) k (interiorNeighbour i j r) := by
  funext v
  have pred : i-1+1 = i := by omega
  fin_cases r
  all_goals unfold neighbourReading
  all_goals simp only [pow_succ',pow_zero,Equiv.Perm.mul_apply,Equiv.Perm.one_apply]
  · simp [reading,localReading,point,pointReading,interiorNeighbour,firstRowNeighbour,turn,down]
  · rw [phi_down_two]
    simp [reading,localReading,point,pointReading,interiorNeighbour,firstRowNeighbour,turn,up]
  · rw [phi_down_two,phi_up_two A c _ _ _ positive]
    simp [reading,localReading,point,pointReading,interiorNeighbour,firstRowNeighbour,turn,down,pred,Nat.add_comm]
  · rw [phi_down_two,phi_up_two A c _ _ _ positive,phi_down_one]
    simp [reading,localReading,point,pointReading,interiorNeighbour,firstRowNeighbour,turn,up,pred,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
  · rw [phi_down_two,phi_up_two A c _ _ _ positive,phi_down_one,
      phi_up_one A c _ _ _ (by omega)]
    simp [reading,localReading,point,pointReading,interiorNeighbour,firstRowNeighbour,turn,down,pred,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
  · rw [phi_down_two,phi_up_two A c _ _ _ positive,phi_down_one,
      phi_up_one A c _ _ _ (by omega),phi_down_zero]
    simp [reading,localReading,point,pointReading,interiorNeighbour,firstRowNeighbour,turn,up,pred,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

theorem interior_neighbours_distinct
    (two : GoertzelV24OrbitFaceTwoSided.OrbitFacesTwoSided (TriangularRefinement.map (k := k) A))
    (L : Labels (V := V) A) (c : C) (distinct : Function.Injective (fun s => L.vertex (c,s)))
    (i j : ℕ) (h : i+j+1 < k) (positive : 0 < i) :
    Function.Injective (FanHoleStar.neighbour (n := 6)
      (CubicDualGeometry.dual (TriangularRefinement.map (k := k) A) two)
      (c,(down k i j h,2))) := by
  intro r s same
  have readings := congrArg (faceReading L) same
  rw [dual_neighbour_reading,dual_neighbour_reading,
    interior_neighbour_reading L c i j h positive,
    interior_neighbour_reading L c i j h positive] at readings
  exact interiorNeighbour_injective i j positive
    (pointReading_injective (fun s => L.vertex (c,s)) distinct k readings)

end
end FourColor.TriangularRefinementCoordinates
