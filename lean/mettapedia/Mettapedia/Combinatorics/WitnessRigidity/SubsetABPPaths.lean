import Mettapedia.Combinatorics.WitnessRigidity.SubsetABPHistory

/-!
# Exactly one possible state after a prefix
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SubsetABP
open Finset EdgeWidth CutChain PermutationCuts
open scoped Classical

variable {K : Type*} [Field K] {n : ℕ}

noncomputable section

theorem left (w : Weight K n) (x : Fin n → Fin n) (k : ℕ) (hk : k ≤ n) (s : Node n k) :
    (machine w).left x k s = if seen x k = s.val then weight w x k else 0 := by
  induction k with
  | zero =>
    have e : s.val = ∅ := card_eq_zero.mp (count s)
    rw [Program.left]
    simp [seen,weight,begin_empty,e,machine]
  | succ k ih =>
    have h : k < n := hk
    rw [Program.advance (machine w) x h s]
    by_cases a : (seen x k).card = k
    · let u : Node n k := ⟨seen x k,mem_powersetCard.mpr ⟨subset_univ _,a⟩⟩
      erw [sum_eq_single (u : (machine w).State k)]
      · rw [ih h.le u,next w u s,ite_eq_left (show seen x k = u.val from rfl),update x h,product w x h]
        by_cases e : insert (x ⟨k,h⟩) (seen x k) = s.val
        · rw [ite_eq_left e,ite_eq_left e.symm]
        rw [ite_eq_right e,ite_eq_right (Ne.symm e),mul_zero]
      · intro t _ b
        have d : seen x k ≠ (t : Node n k).val := fun e => b (Subtype.ext e.symm)
        rw [ih h.le t,ite_eq_right d,zero_mul]
      exact fun z => False.elim (z (mem_univ _))
    rw [ite_eq_right (mt (enough x h s) a)]
    apply sum_eq_zero
    intro t _
    have d : seen x k ≠ (t : Node n k).val := fun e => a ((congrArg card e).trans (count t))
    rw [ih h.le t,ite_eq_right d,zero_mul]

end

end Mettapedia.Combinatorics.WitnessRigidity.SubsetABP
