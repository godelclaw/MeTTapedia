import Mettapedia.Combinatorics.WitnessRigidity.JointRankWords

/-!
# Each subset contributes a separate block under independent omission
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.JointRank
open Matrix Finset
open scoped Classical

variable {I X Y K : Type*} [Field K] [Fintype X] [Fintype Y]
  [DecidableEq I] (F : Finset (Finset I))

/-- Keep the word itself fixed while forgetting some of the available tests. -/
noncomputable def zeta (X K : Type*) [Zero K] [One K] : Matrix (X × ↥F) (X × ↥F) K :=
  Matrix.of fun x y => if x.1 = y.1 ∧ y.2.val ⊆ x.2.val then 1 else 0

theorem unit_det (X K : Type*) [Fintype X] [Field K] : (zeta F X K).det = 1 := by
  apply SwitchCut.det_by_price _ (fun x => x.2.val.card)
  · intro x
    simp [zeta]
  intro x y nz ne
  simp [zeta] at nz
  apply card_lt_card
  refine ⟨nz.2,fun e => ne ?_⟩
  exact Prod.ext nz.1 (Subtype.ext (Subset.antisymm e nz.2))

def together (M : ↥F → Matrix X Y K) : Matrix (X × ↥F) (Y × ↥F) K :=
  Matrix.of fun x y => ∑ s : ↥F,
    if s.val ⊆ x.2.val ∧ s.val ⊆ y.2.val then M s x.1 y.1 else 0

omit [Fintype Y] in
theorem first (M : ↥F → Matrix X Y K) (x : X × ↥F) (y : Y × ↥F) :
    (zeta F X K * blockDiagonal M) x y =
      if y.2.val ⊆ x.2.val then M y.2 x.1 y.1 else 0 := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [blockDiagonal_apply,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    zeta,of_apply,ite_and,ite_mul,zero_mul,one_mul,Finset.sum_ite_eq]

theorem split (M : ↥F → Matrix X Y K) :
    together F M = zeta F X K * blockDiagonal M * (zeta F Y K)ᵀ := by
  ext x y
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_comm]
  simp only [first]
  simp only [transpose_apply,zeta,together,of_apply,ite_and,mul_ite,mul_zero,
    mul_one,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> rfl

theorem rank_together (M : ↥F → Matrix X Y K) :
    (together F M).rank = ∑ s, (M s).rank := by
  rw [split,rank_mul_eq_left_of_det_ne_zero _ _ (by rw [det_transpose,unit_det]; exact one_ne_zero),
    rank_mul_eq_right_of_det_ne_zero _ _ ((unit_det _ _ _).trans_ne one_ne_zero),SwitchCut.block_rank]

end Mettapedia.Combinatorics.WitnessRigidity.JointRank
