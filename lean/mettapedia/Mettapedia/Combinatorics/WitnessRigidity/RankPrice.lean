import Mettapedia.Combinatorics.WitnessRigidity.FullFibre

/-!
# A concave price for excess affine dimension

From the second dimension onwards each step halves the gap to one. A lost direction may be used at twice its former
scale on the other branch.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Filtration

variable {r s a : ℕ}

def price (r : ℕ) : ℚ := if r = 0 then 0 else if r = 1 then 1/4 else 1 - 2 / 2^r

@[simp] theorem price_zero : price 0 = 0 := by simp [price]

theorem price_small (h : r ≤ 3) : price r = r/4 := by
  interval_cases r <;> norm_num [price]

theorem price_eq (h : 2 ≤ r) : price r = 1 - 2 / 2^r := by
  rw [price,ite_eq_right (by omega),ite_eq_right (by omega)]

theorem price_lt (r : ℕ) : price r < 1 := by
  unfold price
  split_ifs
  · norm_num
  · norm_num
  exact sub_lt_self (1:ℚ) (div_pos (by norm_num : (0:ℚ) < 2) (pow_pos (by norm_num : (0:ℚ) < 2) r))

theorem price_step (h : 2 ≤ r) : 2 * price (r+1) = 1 + price r := by
  rw [price_eq (by omega),price_eq h,pow_succ]
  ring

theorem price_mono : Monotone price := by
  apply monotone_nat_of_le_succ
  intro r
  by_cases h : 2 ≤ r
  · linarith [price_lt r,price_step h]
  interval_cases r <;> norm_num [price]

theorem price_big (h : 3 ≤ a) (t : 4 ≤ s+a) :
    2 * price (s+a) ≤ price s + 2 * price a := by
  by_cases z : s = 0
  · simp [z]
  by_cases o : s = 1
  · subst s
    rw [add_comm,price_step (by omega),price_small (r := 1) (by decide)]
    have b := price_mono h
    rw [price_small (by decide)] at b
    norm_num at b ⊢
    linarith
  have sa := price_mono (show 2 ≤ s by omega)
  have sb := price_mono h
  rw [price_small (by decide)] at sa sb
  norm_num at sa sb
  linarith [price_lt (s+a)]

theorem price_little (h : 1 ≤ a) (g : a ≤ 2) (t : 4 ≤ s+a) :
    2 * price (s+a) ≤ price s + (3+a)/4 := by
  have p := price_step (show 2 ≤ s by omega)
  interval_cases a
  · norm_num
    linarith
  have e := price_step (show 2 ≤ s+1 by omega)
  have low := price_mono (show 2 ≤ s by omega)
  norm_num [price_small (r := 2) (by decide)] at low ⊢
  linarith

end Filtration

end Mettapedia.Combinatorics.WitnessRigidity
