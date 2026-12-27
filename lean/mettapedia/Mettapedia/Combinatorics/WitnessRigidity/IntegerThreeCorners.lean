import Mettapedia.Combinatorics.WitnessRigidity.IntegerThreeSquares

/-!
# A signed rank-one square contributes either zero or four times its first entry
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.IntegerThree
open Finset Matrix
open scoped Classical

variable {T : Type*} [Fintype T] {d : ℤ} {X Y Z : Rows T}

theorem sign_sum (p q r s : ℤ)
    (a : p^2 = q^2) (b : p^2 = r^2) (c : p^2 = s^2) (e : p*s = q*r) :
    p + q + r + s = 0 ∨ p + q + r + s = 4*p := by
  by_cases z : p = 0
  · rw [z] at a b c
    have u := sq_eq_zero_iff.mp (a.symm.trans (by norm_num))
    have v := sq_eq_zero_iff.mp (b.symm.trans (by norm_num))
    have w := sq_eq_zero_iff.mp (c.symm.trans (by norm_num))
    simp [z,u,v,w]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp a.symm with u|u <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp b.symm with v|v <;>
    rw [u,v] at e ⊢
  · right
    rw [mul_left_cancel₀ z e]
    ring
  · left
    rw [mul_left_cancel₀ z e]
    ring
  · left
    rw [neg_mul,← mul_neg] at e
    rw [mul_left_cancel₀ z e]
    ring
  left
  rw [neg_mul_neg] at e
  rw [mul_left_cancel₀ z e]
  ring

def corner (Y Z : Rows T) (s r : T) : ℤ :=
  cell Y Z 1 2 r * cell Y Z 0 0 s + cell Y Z 0 2 r * cell Y Z 1 0 s +
  cell Y Z 1 0 r * cell Y Z 0 2 s + cell Y Z 0 0 r * cell Y Z 1 2 s

theorem four_or_zero (h : Represents d X Y Z) (l : Line X) (nz : d ≠ 0) (s r : T) :
    corner Y Z s r = 0 ∨ corner Y Z s r = 4 * (cell Y Z 1 2 r * cell Y Z 0 0 s) := by
  unfold corner
  apply sign_sum
  · simp only [mul_pow,squares h l nz]
    have a := l _ _ (diagonal_null h 1) (diagonal_null h 0) r s
    linear_combination cell Y Z 2 2 r * cell Y Z 0 0 s * a
  · simp only [mul_pow,squares h l nz]
    have a := l _ _ (diagonal_null h 2) (diagonal_null h 0) r s
    linear_combination cell Y Z 1 1 r * cell Y Z 0 0 s * a
  · exact ratios h l nz _ _ _ _ _ _
  unfold cell
  ring

end Mettapedia.Combinatorics.WitnessRigidity.IntegerThree
