import MettapediaFourColor.LocalPortMinorityNames

/-!
# A Boolean column for all assignments

Rows are natural numbers below 2^d. A set of rows is a natural
number whose x-th bit records membership of row x. Exchanging the
two halves of each block precomposes a column with a bit toggle.
-/
namespace FourColor.Augment.Local.Port.Dual.Minority
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Board

def fill (d : ℕ) : ℕ := 2 ^ (2^d) - 1

def input (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => if d = i then fill d <<< 2^d
    else input i d ||| (input i d <<< 2^d)

theorem fill_at (d x : ℕ) : (fill d).testBit x = decide (x < 2^d) :=
  Nat.testBit_two_pow_sub_one _ _

theorem input_at (i d x : ℕ) :
    (input i d).testBit x = (decide (x < 2^d) && x.testBit i) := by
  induction d generalizing x with
  | zero =>
    rw [input,Nat.zero_testBit]
    by_cases h : x < 1
    · simp [show x = 0 by omega]
    simp [h]
  | succ d ih =>
    rw [input,pow_succ]
    by_cases same : d = i
    · subst i
      rw [ite_eq_left rfl,Nat.testBit_shiftLeft,fill_at]
      by_cases small : x < 2^d
      · rw [Nat.testBit_lt_two_pow small,decide_eq_false (by omega : ¬ x ≥ 2^d)]; simp
      rw [decide_eq_true (by omega : x ≥ 2^d)]
      by_cases big : x < 2^d*2
      · have bit : x.testBit d = true := by
          conv => lhs; arg 1; rw [show x = 2^d+(x-2^d) by omega]
          rw [Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow (by omega : x-2^d < 2^d)]
          rfl
        simp [big,bit,show x - 2^d < 2^d by omega]
      simp [big,show ¬x - 2^d < 2^d by omega]
    rw [ite_eq_right same,Nat.testBit_or,Nat.testBit_shiftLeft,ih,ih]
    by_cases small : x < 2^d
    · simp [small,show ¬ x ≥ 2^d by omega,show x < 2^d*2 by omega]
    by_cases big : x < 2^d*2
    · simp only [decide_eq_false small,decide_eq_true big,decide_eq_true (by omega : x ≥ 2^d),
        decide_eq_true (by omega : x - 2^d < 2^d),Bool.true_and,Bool.false_and,Bool.false_or]
      by_cases low : i < d
      · symm
        conv => lhs; arg 1; rw [show x = 2^d+(x-2^d) by omega]
        exact Nat.testBit_two_pow_add_gt low _
      have bound : 2^d*2 ≤ 2^i :=
        pow_succ (2 : ℕ) d ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : d+1 ≤ i)
      rw [Nat.testBit_lt_two_pow (by omega : x-2^d < 2^i),
        Nat.testBit_lt_two_pow (by omega : x < 2^i)]
    simp [small,big,show ¬x - 2^d < 2^d by omega]

theorem xor_low (x i : ℕ) (low : x.testBit i = false) :
    x ^^^ 2^i = 2^i + x := by
  induction i generalizing x with
  | zero =>
    rw [Nat.testBit_zero] at low
    have div : (x ^^^ 1) / 2 = x / 2 := by rw [Nat.xor_div_two]; simp
    have odd : (x ^^^ 1) % 2 = 1 := by rw [Nat.xor_mod_two_eq_one]; simp_all
    rw [pow_zero]
    simp at low
    omega
  | succ i ih =>
    rw [Nat.testBit_succ] at low
    have div : (x ^^^ 2^(i+1)) / 2 = 2^i + x / 2 := by
      rw [Nat.xor_div_two,pow_succ,Nat.mul_div_cancel _ (by decide : 0 < 2),ih _ low]
    have odd : (x ^^^ 2^(i+1)) % 2 = 1 ↔ x % 2 = 1 := by
      rw [Nat.xor_mod_two_eq_one,pow_succ]; simp
    rw [pow_succ] at *
    omega

def flip (d i s : ℕ) :=
  ((s <<< (2^i)) &&& input i d) ||| ((s >>> (2^i)) &&& (fill d ^^^ input i d))

theorem flip_at (d i s x : ℕ) (h : x < 2 ^ d) :
    (flip d i s).testBit x = s.testBit (x ^^^ 2^i) := by
  rw [flip,Nat.testBit_or,Nat.testBit_and,Nat.testBit_and,Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight,input_at,Nat.testBit_xor,fill_at,input_at,decide_eq_true h]
  cases bit : x.testBit i with
  | false => simp [xor_low x i bit]
  | true =>
    have off : (x ^^^ 2^i).testBit i = false := by simp [Nat.testBit_xor,bit]
    have eq := xor_low _ _ off
    rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] at eq
    simp [show x ≥ 2^i by omega,show x - 2^i = x ^^^ 2^i by omega]

end Board

end
end FourColor.Augment.Local.Port.Dual.Minority
