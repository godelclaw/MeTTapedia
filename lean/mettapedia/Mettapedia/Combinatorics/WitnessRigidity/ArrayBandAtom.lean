import Mathlib.Data.Nat.Choose.Central
import Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgradeCoefficient

/-!
# A finite anti-concentration estimate for a uniformly chosen subset
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}


theorem central (n : ℕ) :
    (n+1)*n.centralBinom^2 ≤ (4^n)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply le_of_mul_le_mul_left _ (show 0 < (n+1)^2 by positivity)
    rw [pow_succ 4 n]
    calc
      _ = (n+2)*((n+1)*(n+1).centralBinom)^2 := by ring
      _ = (n+2)*(2*(2*n+1))^2*n.centralBinom^2 := by
        rw [Nat.succ_mul_centralBinom_succ]
        ring
      _ ≤ ((n+1)^2*16*(n+1))*n.centralBinom^2 := by
        apply Nat.mul_le_mul_right
        nlinarith
      _ ≤ _ := by
        have := Nat.mul_le_mul_left ((n+1)^2*16) ih
        linarith

theorem atom (k l : ℕ) :
    l * (2*l^2).choose k ≤ 2^(2*l^2) := by
  apply (Nat.mul_le_mul_left l (Nat.choose_le_centralBinom k (l^2))).trans
  rw [pow_mul,show (2:ℕ)^2 = 4 by decide]
  have hh : (l*(l^2).centralBinom)^2 ≤ (4^(l^2))^2 := by
    rw [mul_pow]
    exact (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans (central _)
  exact le_of_not_gt fun h => hh.not_gt (Nat.pow_lt_pow_left h (by decide))

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
