import Mettapedia.Combinatorics.WitnessRigidity.OrderedBlocksCount
import Mathlib.Combinatorics.Enumerative.Stirling

/-!
# The factorial-weighted Stirling cancellation by a telescoping difference
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CycleMask
open Finset
open scoped Classical

noncomputable section

def summand (n k : ℕ) : ℤ :=
  (-1:ℤ)^(n+k) * k.factorial * Nat.stirlingSecond n k

def flux (n k : ℕ) : ℤ := k * summand n k

theorem difference (n k : ℕ) :
    summand (n+1) (k+1) = summand n k + flux n k - flux n (k+1) := by
  unfold flux summand
  rw [Nat.stirlingSecond_succ_succ,Nat.factorial_succ,show n+1+(k+1) = n+k+1+1 by omega,
    show n+(k+1) = n+k+1 by omega,pow_succ,pow_succ]
  push_cast
  ring

theorem cancellation (n : ℕ) :
    (∑ k ∈ range (n+1), (-1:ℤ)^(n+k) * k.factorial * Nat.stirlingSecond n k) = 1 := by
  change (∑ k ∈ range (n+1), summand n k) = 1
  induction n with
  | zero => simp [summand]
  | succ n ih =>
    rw [sum_range_succ',show summand (n+1) 0 = 0 by simp [summand],add_zero]
    simp_rw [difference]
    rw [sum_sub_distrib,sum_add_distrib,ih]
    have a := sum_range_succ (flux n) (n+1)
    rw [sum_range_succ' (flux n) (n+1)] at a
    have e : flux n (n+1) = 0 := by
      simp [flux,summand,Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self n)]
    rw [show flux n 0 = 0 by simp [flux],e,add_zero,add_zero] at a
    rw [a,add_sub_cancel_right]

end

end Mettapedia.Combinatorics.WitnessRigidity.CycleMask
