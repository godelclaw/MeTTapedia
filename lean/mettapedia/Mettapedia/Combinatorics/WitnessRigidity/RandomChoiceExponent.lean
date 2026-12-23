import Mettapedia.Combinatorics.WitnessRigidity.RandomChoiceArithmetic

/-!
# The simultaneous small-test error is at most two to the negative number of groups
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.RandomChoice
open Finset
open scoped Classical


theorem enough (r : ℕ) (h : 5 ≤ r) : 4*r ≤ 2^r := by
  induction r, h using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    rw [pow_succ]
    omega

theorem lists (r : ℕ) (h : 5 ≤ r) :
    (2*r*2^(2*r))^(2^r) ≤ (2:ℕ)^(2^(2*r)) := by
  have he := enough r h
  have hl : 2*r ≤ 2^(2*r) := (show 2*r ≤ 2^r by omega).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  apply le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right (2^(2*r)) hl) (2^r))
  rw [← pow_add,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [show 2 * r + 2 * r = 4*r by omega]
  exact (Nat.mul_le_mul_right (2^r) he).trans_eq (by rw [← pow_add,two_mul])

theorem scaled (r : ℕ) (hr : 5 ≤ r) :
    (2:ℚ)^r * (3/4)^(2*(2*r)) ≤ 1/4 := by
  rw [← Nat.mul_assoc,pow_mul,← mul_pow]
  exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hr).trans (by norm_num)

theorem local_price (r : ℕ) (hr : 5 ≤ r) :
    (↑(2*r*2^(2*r) : ℕ) : ℚ)^(2^r) *
      (↑(2^r : ℕ) * (3/4 : ℚ)^(2*(2*r)))^(2^(2*r)) ≤ (1/2 : ℚ)^(2^(2*r)) := by
  have h : (↑(2*r*2^(2*r) : ℕ) : ℚ)^(2^r) ≤ (2:ℚ)^(2^(2*r)) := by
    exact_mod_cast lists r hr
  have hh : ↑(2^r : ℕ) * (3/4 : ℚ)^(2*(2*r)) ≤ 1/4 := by
    push_cast
    exact scaled r hr
  refine (mul_le_mul h (pow_le_pow_left₀ (by positivity) hh _) (by positivity)
    (by positivity)).trans_eq ?_
  rw [← mul_pow]
  norm_num

end Mettapedia.Combinatorics.WitnessRigidity.RandomChoice
