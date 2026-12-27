import Mettapedia.Combinatorics.WitnessRigidity.JointRankLift
import Mettapedia.Combinatorics.WitnessRigidity.EdgeRankSum

/-!
# An upper bound when tests share arbitrary local computations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.JointRank
open Matrix Finset
open scoped Classical

variable {I X Y K : Type*} [Field K] [Fintype X] [Fintype Y]
  [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
theorem sum_rank {T : Type*} (P : T → Matrix X Y K) (s : Finset T) :
    (∑ i ∈ s, P i).rank ≤ ∑ i ∈ s, (P i).rank := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s n ih =>
    rw [sum_insert n,sum_insert n]
    exact (EdgeRank.addition _ _).trans (Nat.add_le_add_left ih _)

variable (F : Finset (Finset I)) (a : Finset I → K) (M : I → Matrix X Y K)

def combine : Matrix X Y K := Matrix.of fun x y => observe F a (fun i => M i x y)

omit [Fintype X] [Fintype Y] [Fintype I] [DecidableEq I] in
theorem diagonal :
    combine F a M = ∑ s : ↥F, a s.val •
       (word (A := fun _ => X) (B := fun _ => Y) M s.val).submatrix
         (fun x _ => x) (fun y _ => y) := by
  ext x y
  simp only [combine,of_apply,observe,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    submatrix_apply,word]

theorem bound : (combine F a M).rank ≤ volume F a (fun i => (M i).rank) := by
  cases isEmpty_or_nonempty X with
  | inl h => exact (rank_le_card_height _).trans (by simp)
  | inr h =>
  cases isEmpty_or_nonempty Y with
  | inl g => exact (rank_le_card_width _).trans (by simp)
  | inr g =>
  rw [diagonal,volume]
  apply (sum_rank _ _).trans
  refine sum_le_sum fun s _ => ?_
  split
  next e => simp [e]
  next e =>
    rw [rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero e)]
    exact (rank_submatrix_le ..).trans_eq (word_rank (A := fun _ => X) (B := fun _ => Y) M _)

omit [Fintype X] [Fintype Y] [Fintype I] [DecidableEq I] in
theorem monotone {r t : I → ℕ} (h : ∀ i, r i ≤ t i) :
    volume F a r ≤ volume F a t := by
  apply sum_le_sum
  intro s _
  split
  · exact le_rfl
  exact prod_le_prod' fun i _ => h i

end Mettapedia.Combinatorics.WitnessRigidity.JointRank
