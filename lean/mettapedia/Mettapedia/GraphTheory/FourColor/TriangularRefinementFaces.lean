import Mettapedia.GraphTheory.FourColor.TriangularRefinement
import Mettapedia.GraphTheory.FourColor.GoertzelV24HexFaceRungType

/-!
# Facial walks supplied by literal triangular refinement

Original corners follow the coarse face permutation. Noncorner points on
a coarse edge cross into its other cell in three steps and return in three
more. Interior points have a six-step walk inside their original cell.
These are identities of the actual dart permutation, not supplied faces.
-/

namespace Mettapedia.GraphTheory.FourColor.TriangularRefinementFaces

open TriangularRefinement TriangularCellSubdivision
open GoertzelV24HexFaceRungType

noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {C : Type} [Fintype C] [DecidableEq C]
variable (A : Coarse C) {k : ℕ} [NeZero k]

def turn (d : TriangularCellSubdivision.Dart k) : TriangularCellSubdivision.Dart k :=
  (d.1,d.2+1)

theorem phi_down_zero (c : C) (i j : ℕ) (h : i+j+1 < k) :
    (map A).phi (c,(down k i j h,0)) = (c,(up k (i+1) j (by omega),0)) := by
  rw [RotationSystem.phi_apply,map_alpha]
  rw [flip_interior A c _ (by simp [Boundary,down]),flip_down_zero]
  rfl

theorem phi_down_one (c : C) (i j : ℕ) (h : i+j+1 < k) :
    (map A).phi (c,(down k i j h,1)) = (c,(up k i (j+1) (by omega),1)) := by
  rw [RotationSystem.phi_apply,map_alpha]
  rw [flip_interior A c _ (by simp [Boundary,down]),flip_down_one]
  rfl

theorem phi_down_two (c : C) (i j : ℕ) (h : i+j+1 < k) :
    (map A).phi (c,(down k i j h,2)) = (c,(up k i j (by omega),2)) := by
  rw [RotationSystem.phi_apply,map_alpha]
  rw [flip_interior A c _ (by simp [Boundary,down]),flip_down_two]
  rfl

theorem phi_up_zero (c : C) (i j : ℕ) (h : i+j < k) (hj : 0 < j) :
    (map A).phi (c,(up k i j h,0)) = (c,(down k i (j-1) (by omega),2)) := by
  rw [RotationSystem.phi_apply,map_alpha]
  rw [flip_interior A c _ (by simp [Boundary,up,show j ≠ 0 by omega]),
    flip_up_zero _ _ _ _ hj]
  rfl

theorem phi_up_one (c : C) (i j : ℕ) (h : i+j < k) (hi : i+j+1 < k) :
    (map A).phi (c,(up k i j h,1)) = (c,(down k i j hi,0)) := by
  rw [RotationSystem.phi_apply,map_alpha]
  rw [flip_interior A c _ (by simp [Boundary,up,show i+j+1 ≠ k by omega]),
    flip_up_one _ _ _ _ hi]
  rfl

theorem phi_up_two (c : C) (i j : ℕ) (h : i+j < k) (hi : 0 < i) :
    (map A).phi (c,(up k i j h,2)) = (c,(down k (i-1) j (by omega),1)) := by
  rw [RotationSystem.phi_apply,map_alpha]
  rw [flip_interior A c _ (by simp [Boundary,up,show i ≠ 0 by omega]),
    flip_up_two _ _ _ _ hi]
  rfl

theorem phi_boundary (c : C) (s : Fin 3) (t : Fin k) :
    (map A).phi (c,boundaryDart s t) =
      ((A.mate (c,s)).1,turn (boundaryDart (A.mate (c,s)).2 (reverse t))) := by
  rw [RotationSystem.phi_apply,map_alpha]
  rw [flip_boundary]
  rfl

def corner (q : C × Fin 3) : TriangularRefinement.Dart C k :=
  (q.1,boundaryDart q.2 0)

def coarsePhi : Equiv.Perm (C × Fin 3) :=
  Equiv.prodCongr (Equiv.refl C) sideRotation * A.mate

theorem turn_last (s : Fin 3) :
    turn (boundaryDart s (reverse (0 : Fin k))) = boundaryDart (s+1) 0 := by
  fin_cases s <;> simp [turn,boundaryDart,up,reverse]

theorem phi_corner (q : C × Fin 3) :
    (map A).phi (corner (k := k) q) = corner (coarsePhi A q) := by
  rw [corner,phi_boundary,turn_last]
  rfl

theorem corner_pow (q : C × Fin 3) (n : ℕ) :
    ((map A).phi ^ n) (corner (k := k) q) = corner ((coarsePhi A ^ n) q) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pow_succ',Equiv.Perm.mul_apply]
    rw [ih,phi_corner]

def complement (t : Fin k) (ht : 0 < t.val) : Fin k := ⟨k-t.val,by omega⟩

omit [NeZero k] in
theorem complement_positive (t : Fin k) (ht : 0 < t.val) :
    0 < (complement t ht).val := by
  dsimp [complement]
  omega

omit [NeZero k] in
theorem complement_twice (t : Fin k) (ht : 0 < t.val) :
    complement (complement t ht) (complement_positive t ht) = t := by
  apply Fin.ext
  dsimp [complement]
  omega

set_option maxHeartbeats 600000 in
/-- The two internal steps after crossing a noncorner boundary point
remain in the adjacent coarse cell and reach its complementary segment. -/
theorem boundary_half_walk (c : C) (s : Fin 3) (t : Fin k) (ht : 0 < t.val) :
    ((map A).phi ^ 2) (c,turn (boundaryDart s (reverse t))) =
      (c,boundaryDart s (complement t ht)) := by
  fin_cases s
  · change ((map A).phi ^ 2) (c,turn (boundaryDart (0 : Fin 3) (reverse t))) =
      (c,boundaryDart (0 : Fin 3) (complement t ht))
    simp only [pow_two,Equiv.Perm.mul_apply,boundaryDart_zero,turn]
    change (map A).phi ((map A).phi
      (c,(up k (reverse t).val 0 (by omega),1))) = _
    rw [phi_up_one A c _ _ _ (by dsimp [reverse]; omega),phi_down_zero]
    have eq : (reverse t).val+1 = (complement t ht).val := by
      dsimp [reverse,complement]
      omega
    simp only [eq]
  · change ((map A).phi ^ 2) (c,turn (boundaryDart (1 : Fin 3) (reverse t))) =
      (c,boundaryDart (1 : Fin 3) (complement t ht))
    simp only [pow_two,Equiv.Perm.mul_apply,boundaryDart_one,reverse_reverse,turn]
    change (map A).phi ((map A).phi
      (c,(up k t.val (reverse t).val (by dsimp [reverse]; omega),2))) = _
    rw [phi_up_two A c _ _ _ ht,phi_down_one]
    have eq : (reverse t).val+1 = (complement t ht).val := by
      dsimp [reverse,complement]
      omega
    have eq' : t.val-1 = (reverse (complement t ht)).val := by
      dsimp [reverse,complement]
      omega
    simp only [eq,eq']
  · change ((map A).phi ^ 2) (c,turn (boundaryDart (2 : Fin 3) (reverse t))) =
      (c,boundaryDart (2 : Fin 3) (complement t ht))
    simp only [pow_two,Equiv.Perm.mul_apply,boundaryDart_two,reverse_reverse,turn]
    change (map A).phi ((map A).phi
      (c,(up k 0 t.val (by omega),0))) = _
    rw [phi_up_zero A c _ _ _ ht,phi_down_two]
    have eq : t.val-1 = (reverse (complement t ht)).val := by
      dsimp [reverse,complement]
      omega
    simp only [eq]

theorem boundary_three (c : C) (s : Fin 3) (t : Fin k) (ht : 0 < t.val) :
    ((map A).phi ^ 3) (c,boundaryDart s t) =
      ((A.mate (c,s)).1,boundaryDart (A.mate (c,s)).2 (complement t ht)) := by
  rw [show (map A).phi ^ 3 = (map A).phi ^ 2 * (map A).phi by group]
  simp only [Equiv.Perm.mul_apply]
  rw [phi_boundary,boundary_half_walk]

end
end Mettapedia.GraphTheory.FourColor.TriangularRefinementFaces
