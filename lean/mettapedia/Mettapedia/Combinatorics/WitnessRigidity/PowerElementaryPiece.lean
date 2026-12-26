import Mettapedia.Combinatorics.WitnessRigidity.PowerElementaryTwo

/-!
# Counting the independent entries of one degree block

A squarefree contribution adds a dimension only when both sides
have degree at most one. In degree two this tests the scalar two.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PowerElementary
open Finset PrefixRank
open scoped Classical

variable {n m q k r : ℕ}

open Matrix

variable (K : Type*) [Field K]

theorem off_left (m q k r : ℕ) (t : Fin (k+r+1)) :
    piece K m q k r t true false ≠ 0 ↔
      max r 2 ≤ t.val ∧ t.val ≤ m+r ∧ k+r-t.val ≤ q := by
  simp [piece,Feasible,weight,and_assoc]

theorem off_right (m q k r : ℕ) (t : Fin (k+r+1)) :
    piece K m q k r t false true ≠ 0 ↔
      t.val ≤ m ∧ max r 2 ≤ k+r-t.val ∧ k+r-t.val ≤ q+r := by
  simp [piece,Feasible,weight,and_assoc]

theorem corner_nonzero (m q k r : ℕ) (t : Fin (k+r+1)) :
    piece K m q k r t false false ≠ 0 ↔
      (t.val ≤ m ∧ k+r-t.val ≤ q) ∧ r = 1 ∧ ((k+1 : ℕ) : K) ≠ 0 := by
  simp [piece,Feasible,weight,corner,and_assoc]

theorem extra (hm : 0 < m) (hq : 0 < q) (t : Fin (k+r+1)) :
    (piece K m q k r t true false = 0 ∧ piece K m q k r t false true = 0 ∧
      piece K m q k r t false false ≠ 0) ↔
      r = 1 ∧ ((k+1 : ℕ) : K) ≠ 0 ∧ t.val ≤ 1 ∧ k+r-t.val ≤ 1 := by
  rw [← not_ne_iff,← not_ne_iff (a := piece K m q k r t false true),
    off_left,off_right,corner_nonzero]
  constructor
  · rintro ⟨hl,hr,⟨h₁,h₂⟩,e,nz⟩
    exact ⟨e,nz,by omega,by omega⟩
  · rintro ⟨e,nz,h₁,h₂⟩
    exact ⟨by omega,by omega,⟨by omega,by omega⟩,e,nz⟩

theorem piece_rank (hm : 0 < m) (hq : 0 < q) (hr : 0 < r) (t : Fin (k+r+1)) :
    (piece K m q k r t).rank =
      tick (max (max r 2) (k+r-q) ≤ t.val ∧ t.val < m+r+1) +
      tick (k-q ≤ t.val ∧ t.val < min (m+1) (k+r+1-max r 2)) +
      tick (r = 1 ∧ ((k+1 : ℕ) : K) ≠ 0 ∧ k+r-1 ≤ t.val ∧ t.val < 2) := by
  rw [two_formula _ (by simp [piece,weight]), extra K hm hq, off_left, off_right]
  exact congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (tick_iff (by omega)) (tick_iff (by omega)))
    (tick_iff (and_congr_right' (and_congr_right' (by omega))))

end Mettapedia.Combinatorics.WitnessRigidity.PowerElementary
