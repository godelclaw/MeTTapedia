import Mettapedia.Combinatorics.WitnessRigidity.SelectiveBankColumns

/-!
# A common scale for the two exceptional events
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SelectiveBank
open Finset
open scoped Classical

noncomputable section

variable {m : ℕ}

def scale (m : ℕ) := 2^(3*2^m)

theorem width_le (m : ℕ) : width m ≤ 32*2^m := by
  have := Nat.div_le_self (8*2^m) m
  unfold width group
  omega

theorem width_cost (m : ℕ) : width m * m ≤ 32*2^m := by
  unfold width group
  rw [mul_assoc]
  have := Nat.div_mul_le_self (8*2^m) m
  omega

theorem group_large (hm : 14 ≤ m) : 7*2^m ≤ group m * m := by
  have ht := Nat.lt_two_pow_self (n := m)
  have he := Nat.mod_add_div (8*2^m) m
  have hh := Nat.mod_lt (8*2^m) (show 0 < m by omega)
  rw [mul_comm m] at he
  unfold group
  omega

theorem width_pos (hm : 14 ≤ m) : 0 < width m := by
  have hg := group_large hm
  have hh : 0 < 2^m := by positivity
  unfold width
  by_contra! h
  have he : group m = 0 := by omega
  rw [he,zero_mul] at hg
  omega

theorem scale_dense (hm : 14 ≤ m) : width m * scale m ≤ 2^(8*2^m) := by
  apply (Nat.mul_le_mul_right _ (width_le m)).trans
  change 2^5 * 2^m * 2^(3*2^m) ≤ 2^(8*2^m)
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by have := Nat.lt_two_pow_self (n := m);omega)

theorem scale_sparse (hm : 14 ≤ m) :
    2^width m * scale m ≤ 2^((m-3)*group m) := by
  unfold width scale
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have he := Nat.mul_le_mul_right (group m) hm
  have hg := group_large hm
  rw [mul_comm (group m)] at hg
  rw [Nat.sub_mul]
  omega

theorem scale_inputs {v : ℕ} (hm : 14 ≤ m) (hv : v ≤ 2*2^m) :
    2^v * 2 < scale m := by
  rw [scale,← pow_succ]
  apply Nat.pow_lt_pow_right (by decide)
  have := Nat.lt_two_pow_self (n := m)
  omega

theorem scale_reduce {a b k n t : ℕ} (hk : 0 < k) (h : k*a ≤ b) (ht : b*n ≤ k*t) :
    a*n ≤ t := by
  apply Nat.le_of_mul_le_mul_left _ hk
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right n h).trans ht

end

end Mettapedia.Combinatorics.WitnessRigidity.SelectiveBank
