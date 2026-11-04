import MettapediaFourColor.TriangularRefinementLabels

/-!
# Exact neighbour readings at a refined coarse edge

The first three neighbours of a noncorner edge point lie on the forward
edge and in the opposite triangular cell. Three more steps give the
corresponding neighbours in the original cell. These formulas retain the
two different third corners of the adjoining cells.
-/

namespace FourColor.TriangularRefinementCoordinates

open Mettapedia.GraphTheory.FourColor
open TriangularCellSubdivision TriangularRefinementFaces

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C V : Type} [Fintype C] [DecidableEq C] [DecidableEq V]
  {A : TriangularRefinement.Coarse C} {k : ℕ} [NeZero k]

theorem local_boundary_second_turn (vertices : Fin 3 → V) (s : Fin 3)
    (t : Fin k) (v : V) :
    localReading vertices (turn (turn (boundaryDart s t))) v =
      (k-t.val-1) * weight (vertices s) v +
        t.val * weight (vertices (s+1)) v + weight (vertices (s+2)) v := by
  have bound := t.isLt
  fin_cases s <;> simp [localReading,point,turn,boundaryDart,up,reverse]
  all_goals have eq1 : k - 1 - t.val = k - t.val - 1 := by omega
  all_goals have eq2 : k - (k - 1 - t.val) - 1 = t.val := by omega
  all_goals have eq3 : k-(k-t.val-1)-t.val = 1 := by omega
  all_goals have eq4 : k-1-(k-t.val-1) = t.val := by omega
  all_goals simp [eq1,eq2,eq3,eq4,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] <;> ring

theorem local_boundary_half_target (vertices : Fin 3 → V) (c : C) (s : Fin 3)
    (t : Fin k) (positive : 0 < t.val) (v : V) :
    localReading vertices
      (turn (((TriangularRefinement.map (k := k) A).phi
        (c,turn (boundaryDart s (reverse t)))).2)) v =
      (t.val-1) * weight (vertices s) v +
        (k-t.val) * weight (vertices (s+1)) v + weight (vertices (s+2)) v := by
  have bound := t.isLt
  fin_cases s
  · change localReading vertices (turn (((TriangularRefinement.map A).phi
      (c,turn (boundaryDart (0 : Fin 3) (reverse t)))).2)) v = _
    simp only [boundaryDart_zero,turn]
    change localReading vertices (turn (((TriangularRefinement.map A).phi
      (c,(up k (reverse t).val 0 (by omega),1))).2)) v = _
    rw [phi_up_one A c _ _ _ (by dsimp [reverse]; omega)]
    simp [localReading,point,turn,down,reverse]
    have e1 : k - (k - 1 - t.val + 1) - 1 = t.val-1 := by omega
    have e2 : k - 1 - t.val + 1 = k-t.val := by omega
    have e3 : k-(k-t.val)-1 = t.val-1 := by omega
    simp [e1,e2,e3]
  · change localReading vertices (turn (((TriangularRefinement.map A).phi
      (c,turn (boundaryDart (1 : Fin 3) (reverse t)))).2)) v = _
    simp only [boundaryDart_one,reverse_reverse,turn]
    change localReading vertices (turn (((TriangularRefinement.map A).phi
      (c,(up k t.val (reverse t).val (by dsimp [reverse]; omega),2))).2)) v = _
    rw [phi_up_two A c _ _ _ positive]
    simp [localReading,point,turn,down,reverse]
    have e1 : k - (t.val-1) - (k-1-t.val+1) = 1 := by omega
    have e2 : k-1-t.val+1 = k-t.val := by omega
    have e3 : k-(t.val-1)-(k-t.val) = 1 := by omega
    simp [e1,e2,e3,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] <;> ring
  · change localReading vertices (turn (((TriangularRefinement.map A).phi
      (c,turn (boundaryDart (2 : Fin 3) (reverse t)))).2)) v = _
    simp only [boundaryDart_two,reverse_reverse,turn]
    change localReading vertices (turn (((TriangularRefinement.map A).phi
      (c,(up k 0 t.val (by omega),0))).2)) v = _
    rw [phi_up_zero A c _ _ _ positive]
    simp [localReading,point,turn,down]
    have e1 : k-1-(t.val-1) = k-t.val := by omega
    simp [e1,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

theorem boundary_half_cell (c : C) (s : Fin 3) (t : Fin k) (positive : 0 < t.val) :
    ((TriangularRefinement.map (k := k) A).phi
      (c,turn (boundaryDart s (reverse t)))).1 = c := by
  fin_cases s
  · change ((TriangularRefinement.map A).phi
      (c,(up k (reverse t).val 0 (by omega),1))).1 = c
    rw [phi_up_one A c _ _ _ (by dsimp [reverse]; omega)]
  · change ((TriangularRefinement.map A).phi
      (c,turn (boundaryDart (1 : Fin 3) (reverse t)))).1 = c
    simp only [boundaryDart_one,reverse_reverse,turn]
    change ((TriangularRefinement.map A).phi
      (c,(up k t.val (reverse t).val (by dsimp [reverse]; omega),2))).1 = c
    rw [phi_up_two A c _ _ _ positive]
  · change ((TriangularRefinement.map A).phi
      (c,turn (boundaryDart (2 : Fin 3) (reverse t)))).1 = c
    simp only [boundaryDart_two,reverse_reverse,turn]
    change ((TriangularRefinement.map A).phi
      (c,(up k 0 t.val (by omega),0))).1 = c
    rw [phi_up_zero A c _ _ _ positive]

/-- Read the endpoint of the dart at a specified place around the source
vertex. On the cubic map this is a turn after a facial walk. -/
def neighbourReading (L : Labels (V := V) A) (d : TriangularRefinement.Dart C k)
    (r : ℕ) : V → ℕ :=
  reading L ((TriangularRefinement.map (k := k) A).rho
    (((TriangularRefinement.map (k := k) A).phi ^ r) d))

theorem boundary_neighbour_zero (L : Labels (V := V) A) (c : C) (s : Fin 3)
    (t : Fin k) (v : V) :
    neighbourReading L (c,boundaryDart s t) 0 v =
      (k-(t.val+1)) * weight (L.vertex (c,s)) v +
        (t.val+1) * weight (L.vertex (c,s+1)) v := by
  exact local_boundary_turn (fun q => L.vertex (c,q)) s t v

theorem boundary_neighbour_one (L : Labels (V := V) A) (c : C) (s : Fin 3)
    (t : Fin k) (v : V) :
    neighbourReading L (c,boundaryDart s t) 1 v =
      (k-t.val-1) * weight (L.vertex (c,s)) v +
        t.val * weight (L.vertex (c,s+1)) v +
          weight (L.vertex ((A.mate (c,s)).1,(A.mate (c,s)).2+2)) v := by
  unfold neighbourReading
  rw [pow_one,phi_boundary]
  change localReading (fun q => L.vertex ((A.mate (c,s)).1,q))
    (turn (turn (boundaryDart _ _))) v = _
  rw [local_boundary_second_turn,L.mate_start (c,s),L.mate_end (c,s)]
  have bound := t.isLt
  have e1 : k-(reverse t).val-1 = t.val := by dsimp [reverse]; omega
  have e2 : (reverse t).val = k-t.val-1 := by dsimp [reverse]; omega
  rw [e1,e2]
  simp only [Prod.fst,Prod.snd]
  omega

theorem boundary_neighbour_two (L : Labels (V := V) A) (c : C) (s : Fin 3)
    (t : Fin k) (positive : 0 < t.val) (v : V) :
    neighbourReading L (c,boundaryDart s t) 2 v =
      (k-t.val) * weight (L.vertex (c,s)) v +
        (t.val-1) * weight (L.vertex (c,s+1)) v +
          weight (L.vertex ((A.mate (c,s)).1,(A.mate (c,s)).2+2)) v := by
  unfold neighbourReading
  simp only [pow_two,Equiv.Perm.mul_apply,phi_boundary]
  simp only [reading,TriangularRefinement.map_rho,boundary_half_cell _ _ _ positive]
  change localReading _ (turn (((TriangularRefinement.map A).phi
    (_,turn (boundaryDart _ _))).2)) v = _
  rw [local_boundary_half_target _ _ _ _ positive,L.mate_start (c,s),L.mate_end (c,s)]
  simp only [Prod.fst,Prod.snd]
  omega

theorem boundary_neighbour_shift_three (L : Labels (V := V) A)
    (c : C) (s : Fin 3) (t : Fin k) (positive : 0 < t.val) (r : ℕ) :
    neighbourReading L (c,boundaryDart s t) (r+3) =
      neighbourReading L ((A.mate (c,s)).1,
        boundaryDart (A.mate (c,s)).2 (complement t positive)) r := by
  unfold neighbourReading
  rw [pow_add,Equiv.Perm.mul_apply,boundary_three]

end
end FourColor.TriangularRefinementCoordinates
