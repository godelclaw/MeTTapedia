import Mettapedia.Combinatorics.WitnessRigidity.TriggerFormula

/-!
# Linear budgets for both program choice and free observations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger
open FiberCorner
open scoped Classical

noncomputable section

variable {D n : ℕ}

def rate (D : ℕ) := 4 * FiberReserve.divisor (denominator D)

def repeatCount (D : ℕ) := copies (100*rate D)

theorem basic (D : ℕ) :
    0 < denominator D ∧ D ≤ rate D ∧ 5*denominator D ≤ rate D := by
  have hp : 0 < denominator D := by unfold denominator; omega
  have hd : D ≤ denominator D := by
    unfold denominator FiberReserve.divisor
    nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) D]
  refine ⟨hp,hd.trans ?_,?_⟩ <;> unfold rate FiberReserve.divisor <;>
    nlinarith [Nat.mul_le_mul_right (denominator D) hp]

theorem rate_pos (D : ℕ) : 0 < rate D := by
  obtain ⟨hp,_,hh⟩ := basic D
  omega

theorem copies_pos (D : ℕ) : 0 < repeatCount D := by
  have := rate_pos D
  exact Nat.mul_pos (by decide) (Nat.clog_pos (by decide) (by omega))

theorem enough (hn : rate D ≤ n) :
    100*n ≤ 2*(100*rate D)*(n/rate D) := by
  have hp := rate_pos D
  have hu := Nat.mod_add_div n (rate D)
  have he := Nat.mod_lt n hp
  have hh := Nat.le_mul_of_pos_right (rate D) (Nat.div_pos hn hp)
  rw [mul_assoc,mul_assoc]
  omega

theorem reserve_bound (D n : ℕ) : 4*(n/rate D)+n/rate D ≤ limit n D := by
  apply (Nat.le_div_iff_mul_le (basic D).1).mpr
  rw [show 4*(n/rate D)+n/rate D = n/rate D*5 by omega, mul_assoc]
  exact (Nat.mul_le_mul_left _ (basic D).2.2).trans (Nat.div_mul_le_self _ _)

theorem ball_bound {I : Type} [Fintype I] (hn : rate D ≤ Fintype.card I) :
    2^(Fintype.card I/rate D) * (RereadGap.ball I (4*(Fintype.card I/rate D))).card ≤
      2^limit (Fintype.card I) D := by
  obtain ⟨hp,_,hh⟩ := basic D
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show Fintype.card I / rate D ≤ 4*(Fintype.card I / rate D) by omega))).trans
  apply (FiberReserve.toll hp (by omega) ?_).le
  rw [mul_comm 4,mul_assoc]
  exact Nat.div_mul_le_self _ _

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger
