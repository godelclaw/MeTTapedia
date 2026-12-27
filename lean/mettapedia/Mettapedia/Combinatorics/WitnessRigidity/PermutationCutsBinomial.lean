import Mettapedia.Combinatorics.WitnessRigidity.PermutationCutsMinor

/-!
# The weight of a chain with two new positions at a time
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PermutationCuts
open Finset CutChain
open scoped Classical

variable {K I T : Type*} [Field K] [Fintype I] [DecidableEq I] [Fintype T]

noncomputable section

theorem partial_sum (n m : ℕ) :
    ∑ i ∈ range (m+1), (n+1).choose (2*i) =
      ∑ i ∈ range (2*m+1), n.choose i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,ih,show 2*(m+1)+1 = 2*m+1+1+1 by omega,
      sum_range_succ _ (2*m+1+1),sum_range_succ _ (2*m+1),add_assoc,
      show 2*(m+1) = (2*m+1).succ by omega,Nat.choose_succ_succ]

theorem even_sum (n : ℕ) :
    ∑ i ∈ range ((n+1)/2+1), (n+1).choose (2*i) = 2^n := by
  rw [partial_sum]
  have e : 2*((n+1)/2)+1 = n+1 ∨ 2*((n+1)/2)+1 = n+1+1 := by omega
  rcases e with u|u
  · rw [u,Nat.sum_range_choose]
  rw [u,sum_range_succ,Nat.choose_eq_zero_of_lt (by omega : n < n+1),
    add_zero,Nat.sum_range_choose]

variable {F : (I → I) → K} {c : T → K} {a : T → I → I → K}

theorem matched (h : Supported F) (e : Represents F c a) (C : ℕ → Finset I) (m : ℕ)
    (size : ∀ i ≤ m, (C i).card = 2*i)
    (inc : ∀ i < m, C i ⊆ C (i+1)) (exc : ∀ i < m, Excludes F (C (i+1) \ C i))
    {n : ℕ} (dim : Fintype.card I = n+1) :
    (∑ i ∈ range (2*m+1), n.choose i) ≤ Fintype.card T := by
  rw [← partial_sum]
  refine le_trans (sum_le_sum ?_) (CutChain.lower e C m inc exc)
  intro i hi
  have b := minor h (C i)
  rw [dim,size i (by have := mem_range.mp hi; omega)] at b
  exact b

theorem perfect (h : Supported F) (e : Represents F c a) (C : ℕ → Finset I)
    {n : ℕ} (dim : Fintype.card I = n+1)
    (size : ∀ i ≤ (n+1)/2, (C i).card = 2*i)
    (inc : ∀ i < (n+1)/2, C i ⊆ C (i+1))
    (exc : ∀ i < (n+1)/2, Excludes F (C (i+1) \ C i)) :
    2^n ≤ Fintype.card T := by
  rw [← even_sum,partial_sum]
  exact matched h e C _ size inc exc dim

end

end Mettapedia.Combinatorics.WitnessRigidity.PermutationCuts
