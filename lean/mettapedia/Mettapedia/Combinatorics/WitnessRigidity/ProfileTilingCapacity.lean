import Mettapedia.Combinatorics.WitnessRigidity.ProfileTilingData

/-!
# Checking each column allowance against seven integer row prices
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ProfileTiling
open Finset FractionalSearch
open scoped Classical

noncomputable section

def price : ℕ → ℕ
  | 0 => 32760
  | 1 => 23520
  | 2 => 23100
  | 3 => 42000
  | 4 => 13020
  | 5 => 9450
  | 6 => 6825
  | _ => 0

def test (j : ℕ) := decide (amount j ≤ tally (fun r => price r * copies r j) 7)

def through (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k+1 => through p k && p k

theorem through_all {p : ℕ → Bool} {n : ℕ} (h : through p n = true) :
    ∀ j < n, p j = true := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [through,Bool.and_eq_true] at h
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with e|rfl
    · exact ih h.1 j e
    · exact h.2

theorem all_costs : through test 845 = true := by decide +kernel

theorem capacity (j : Fin 845) :
    amount j.val ≤ ∑ r : Fin 7, price r.val * copies r.val j.val := by
  have e := through_all all_costs j.val j.isLt
  simpa only [test,decide_eq_true_eq,tally_eq] using e

theorem cost : (∑ r : Fin 7, price r.val) = 150675 := by
  rw [← tally_eq]
  decide +kernel

end

end Mettapedia.Combinatorics.WitnessRigidity.ProfileTiling
