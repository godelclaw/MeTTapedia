import MettapediaFourColor.TriangularRefinementBoundaryReadings

/-!
# Six distinct neighbours on either side of a refined edge

Four different coarse corners determine the cyclic neighbour readings of
every interior point of their common edge, independently of the refinement
frequency. In particular, no two positions of the hexagonal rim coincide.
-/

namespace FourColor.TriangularRefinementCoordinates

open Mettapedia.GraphTheory.FourColor
open TriangularCellSubdivision TriangularRefinementFaces

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [DecidableEq V]

def edgeNeighbourWord (vertices : Fin 4 → V) (k t : ℕ) (r : Fin 6) (v : V) : ℕ :=
  let a := weight (vertices 0) v
  let b := weight (vertices 1) v
  let c := weight (vertices 2) v
  let d := weight (vertices 3) v
  match r.val with
  | 0 => (k-t-1)*a + (t+1)*b
  | 1 => (k-t-1)*a + t*b + d
  | 2 => (k-t)*a + (t-1)*b + d
  | 3 => (k-t+1)*a + (t-1)*b
  | 4 => (k-t)*a + (t-1)*b + c
  | _ => (k-t-1)*a + t*b + c

theorem edgeNeighbourWord_injective (vertices : Fin 4 → V)
    (distinct : Function.Injective vertices) (k t : ℕ) (positive : 0 < t) :
    Function.Injective (edgeNeighbourWord vertices k t) := by
  intro r s same
  have atB := congrFun same (vertices 1)
  have atC := congrFun same (vertices 2)
  have atD := congrFun same (vertices 3)
  fin_cases r <;> fin_cases s
  all_goals simp [edgeNeighbourWord,weight,distinct.eq_iff] at atB atC atD ⊢
  all_goals omega

variable {C : Type} [Fintype C] [DecidableEq C]
  {A : TriangularRefinement.Coarse C} {k : ℕ} [NeZero k]

def edgeCorners (L : Labels (V := V) A) (c : C) (s : Fin 3) : Fin 4 → V :=
  ![L.vertex (c,s),L.vertex (c,s+1),L.vertex (c,s+2),
    L.vertex ((A.mate (c,s)).1,(A.mate (c,s)).2+2)]

theorem boundary_neighbour_word (L : Labels (V := V) A) (c : C) (s : Fin 3)
    (t : Fin k) (positive : 0 < t.val) (r : Fin 6) :
    neighbourReading L (c,boundaryDart s t) r.val =
      edgeNeighbourWord (edgeCorners L c s) k t.val r := by
  funext v
  have bound := t.isLt
  have cpos := complement_positive t positive
  have first := L.mate_start (c,s)
  have second := L.mate_end (c,s)
  have sub1 : k-(k-t.val) = t.val := by omega
  have sub2 : k-(k-t.val)-1 = t.val-1 := by omega
  have sub3 : k-(k-t.val+1) = t.val-1 := by omega
  fin_cases r
  · rw [boundary_neighbour_zero]
    simp [edgeNeighbourWord,edgeCorners,Nat.sub_sub]
  · rw [boundary_neighbour_one]
    rfl
  · rw [boundary_neighbour_two L c s t positive]
    rfl
  · change neighbourReading L (c,boundaryDart s t) (0+3) v = _
    rw [boundary_neighbour_shift_three L c s t positive,
      boundary_neighbour_zero,first,second]
    have e1 : k-((complement t positive).val+1) = t.val-1 := by dsimp [complement]; omega
    have e2 : (complement t positive).val+1 = k-t.val+1 := rfl
    simp [e1,e2,sub1,sub2,sub3,edgeNeighbourWord,edgeCorners,Nat.add_comm]
  · change neighbourReading L (c,boundaryDart s t) (1+3) v = _
    rw [boundary_neighbour_shift_three L c s t positive,
      boundary_neighbour_one,first,second]
    have twice := A.involutive (c,s)
    have e1 : k-(complement t positive).val-1 = t.val-1 := by dsimp [complement]; omega
    simp [e1,complement,sub1,sub2,sub3,twice,edgeNeighbourWord,edgeCorners,
      Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
  · change neighbourReading L (c,boundaryDart s t) (2+3) v = _
    rw [boundary_neighbour_shift_three L c s t positive,
      boundary_neighbour_two L _ _ _ cpos,first,second]
    have twice := A.involutive (c,s)
    have e1 : k-(complement t positive).val = t.val := by dsimp [complement]; omega
    simp [e1,complement,sub1,sub2,sub3,twice,edgeNeighbourWord,edgeCorners,
      Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

end
end FourColor.TriangularRefinementCoordinates
