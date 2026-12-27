import Mettapedia.Combinatorics.WitnessRigidity.MenuSumRank

/-!
# The extra rank of rejection in the presence of a blank row and column
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BinaryCut
open Finset Matrix JointRank
open scoped Classical

variable {X Y I K : Type*} [Field K] [Fintype X] [Fintype Y] [Fintype I]

def opposite (R : X → Y → Prop) (x : X) (y : Y) := ¬ R x y

omit [Fintype X] [Fintype Y] in
theorem flip (K : Type*) [Field K] (R : X → Y → Prop) :
    table K (opposite R) = (Matrix.of fun _ _ => (1:K)) - table K R := by
  ext x y
  by_cases h : R x y <;> simp [opposite,h,table]

omit [Fintype X] in
theorem strict {M : Matrix X Y K} (x : X) (y : Y)
    (row : ∀ j, M x j = 0) (col : ∀ i, M i y = 0) :
    M.rank < ((Matrix.of fun _ _ => (1:K)) - M).rank := by
  let N := (Matrix.of fun _ _ => (1:K)) - M
  have sub : LinearMap.ker N.mulVecLin < LinearMap.ker M.mulVecLin := by
    constructor
    · intro v h
      rw [LinearMap.mem_ker, mulVecLin_apply, show N = _ - M from rfl, sub_mulVec,
        sub_eq_zero] at h
      have z := congrFun h x
      simp only [mulVec, dotProduct, of_apply, one_mul, row, zero_mul,sum_const_zero] at z
      rw [LinearMap.mem_ker,mulVecLin_apply,← h]
      funext i
      simpa [mulVec,dotProduct] using z
    · intro back
      have h : Pi.single y 1 ∈ LinearMap.ker M.mulVecLin := by
        rw [LinearMap.mem_ker,mulVecLin_apply,mulVec_single_one]
        exact funext col
      have g := LinearMap.mem_ker.mp (back h)
      rw [mulVecLin_apply,mulVec_single_one] at g
      have e : N x y = 0 := congrFun g x
      simp [N,row] at e
  have d := Submodule.finrank_lt_finrank_of_lt sub
  have e := N.mulVecLin.finrank_range_add_finrank_ker
  have f := M.mulVecLin.finrank_range_add_finrank_ker
  change M.rank < N.rank
  unfold Matrix.rank
  omega

theorem complement (K : Type*) [Field K] {R : X → Y → Prop} (x : X) (y : Y)
    (row : ∀ j, ¬ R x j) (col : ∀ i, ¬ R i y) :
    (table K (opposite R)).rank = (table K R).rank + 1 := by
  let _ : Nonempty X := ⟨x⟩
  let _ : Nonempty Y := ⟨y⟩
  rw [flip]
  apply le_antisymm
  · rw [sub_eq_add_neg,add_comm (table K R).rank]
    apply (EdgeRank.addition _ _).trans
    rw [ones]
    exact Nat.add_le_add_left (by simpa using EdgeRank.scalar (table K R) (-1)) _
  exact strict x y (fun i => by simp [table,row]) (fun i => by simp [table,col])

end Mettapedia.Combinatorics.WitnessRigidity.BinaryCut
