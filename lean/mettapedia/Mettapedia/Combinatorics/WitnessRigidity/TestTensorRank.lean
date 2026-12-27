import Mettapedia.Combinatorics.WitnessRigidity.ResidualKernelPairs
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Rank of the product of two square tests
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TestTensor
open Matrix Finset EdgeRank Equiv
open scoped Classical

variable {K V Y T W X : Type*} [Field K] [Fintype V] [DecidableEq V]
  [Fintype Y] [DecidableEq Y] [Fintype T] [Fintype W] [Fintype X]
open scoped Kronecker

theorem scale [DecidableEq W] (A B C : Matrix W W K) (a : IsUnit A) (c : IsUnit C) :
    (A * B * C).rank = B.rank := by
  rw [rank_mul_eq_left_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).mp c),
    rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).mp a)]

theorem units [DecidableEq W] [DecidableEq X] (A : Matrix W W K) (B : Matrix X X K) (a : IsUnit A) (b : IsUnit B) :
    IsUnit (A ⊗ₖ B) := by
  rw [isUnit_iff_isUnit_det,det_kronecker]
  exact (((isUnit_iff_isUnit_det _).mp a).pow _).mul (((isUnit_iff_isUnit_det _).mp b).pow _)

theorem normal [DecidableEq W] (M : Matrix W W K) :
    ∃ (A B : Matrix W W K) (w : W → K), IsUnit A ∧ IsUnit B ∧ A * M * B = diagonal w := by
  obtain ⟨A,B,e,a,b,h⟩ := M.exists_rank_normal_form
  rw [← diagonal_one,← diagonal_zero,fromBlocks_diagonal,submatrix_diagonal_equiv] at h
  exact ⟨A,B,_,a,b,h⟩

omit [Fintype W] [Fintype X] in
def support (a : W → K) (b : X → K) :
    {z : W × X // a z.1 * b z.2 ≠ 0} ≃ {i : W // a i ≠ 0} × {j : X // b j ≠ 0} where
  toFun z := (⟨z.val.1,left_ne_zero_of_mul z.property⟩,⟨z.val.2,right_ne_zero_of_mul z.property⟩)
  invFun z := ⟨(z.1.val,z.2.val),mul_ne_zero z.1.property z.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem multiplicative (A : Matrix W W K) (B : Matrix X X K) :
    (A ⊗ₖ B).rank = A.rank * B.rank := by
  classical
  obtain ⟨L,R,w,l,r,h⟩ := normal A
  obtain ⟨M,S,x,m,s,k⟩ := normal B
  rw [← scale _ (A ⊗ₖ B) _ (units _ _ l m) (units _ _ r s),← mul_kronecker_mul,
    ← mul_kronecker_mul,h,k,diagonal_kronecker_diagonal,
    ← scale _ A _ l r,← scale _ B _ m s,h,k,rank_diagonal,rank_diagonal,rank_diagonal]
  exact (Fintype.card_congr (support w x)).trans (Fintype.card_prod _ _)

end Mettapedia.Combinatorics.WitnessRigidity.TestTensor
