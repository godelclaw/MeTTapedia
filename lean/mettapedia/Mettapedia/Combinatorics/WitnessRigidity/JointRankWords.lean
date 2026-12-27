import Mettapedia.Combinatorics.WitnessRigidity.JointRankTensor

/-!
# Selected products on full words, including unused coordinates
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.JointRank
open Matrix Finset
open scoped Classical

variable {I K : Type*} [Field K] {A B : I → Type*}
  [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]

open scoped Kronecker

variable (M : ∀ i, Matrix (A i) (B i) K)

def word (s : Finset I) : Matrix (∀ i, A i) (∀ i, B i) K :=
  Matrix.of fun x y => ∏ i ∈ s, M i (x i) (y i)

theorem insert_rank {s : Finset I} {j : I} (h : j ∉ s) :
    (word M (insert j s)).rank = (M j).rank * (word M s).rank := by
  rw [← tensor]
  apply le_antisymm
  · have eq : word M (insert j s) = (M j ⊗ₖ word M s).submatrix
        (fun x => (x j,x)) (fun y => (y j,y)) := by
      ext x y
      simp [word,prod_insert h]
    rw [eq]
    apply rank_submatrix_le
  · have eq : M j ⊗ₖ word M s = (word M (insert j s)).submatrix
        (fun x => Function.update x.2 j x.1) (fun y => Function.update y.2 j y.1) := by
      ext ⟨a,x⟩ ⟨b,y⟩
      simp only [submatrix_apply,kroneckerMap_apply,word,of_apply,prod_insert h,Function.update_self]
      congr 1
      refine prod_congr rfl fun i hi => ?_
      have n : i ≠ j := by rintro rfl; contradiction
      simp [n]
    rw [eq]
    apply rank_submatrix_le

theorem word_rank [∀ i, Nonempty (A i)] [∀ i, Nonempty (B i)] (s : Finset I) :
    (word M s).rank = ∏ i ∈ s, (M i).rank := by
  induction s using Finset.induction_on with
  | empty => simpa [word] using (ones (A := ∀ i, A i) (B := ∀ i, B i) (K := K))
  | @insert j s h ih => rw [insert_rank M h,ih,prod_insert h]

end Mettapedia.Combinatorics.WitnessRigidity.JointRank
